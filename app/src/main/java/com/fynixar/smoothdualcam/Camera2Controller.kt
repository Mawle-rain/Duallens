package com.fynixar.smoothdualcam

import android.Manifest
import android.content.Context
import android.content.pm.PackageManager
import android.graphics.ImageFormat
import android.graphics.Rect
import android.graphics.SurfaceTexture
import android.hardware.camera2.CameraAccessException
import android.hardware.camera2.CameraCaptureSession
import android.hardware.camera2.CameraCharacteristics
import android.hardware.camera2.CameraDevice
import android.hardware.camera2.CameraManager
import android.hardware.camera2.CaptureFailure
import android.hardware.camera2.CaptureRequest
import android.hardware.camera2.CaptureResult
import android.hardware.camera2.TotalCaptureResult
import android.hardware.camera2.params.MeteringRectangle
import android.hardware.camera2.params.OutputConfiguration
import android.hardware.camera2.params.RggbChannelVector
import android.hardware.camera2.params.SessionConfiguration
import android.media.ImageReader
import android.os.Build
import android.os.Handler
import android.os.HandlerThread
import android.os.Looper
import android.os.SystemClock
import android.util.Log
import android.util.Range
import android.util.Size
import android.util.SizeF
import android.view.Surface
import androidx.core.content.ContextCompat
import java.util.Locale
import java.util.concurrent.CountDownLatch
import java.util.concurrent.Executor
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicLong
import kotlin.math.abs
import kotlin.math.atan
import kotlin.math.ln
import kotlin.math.max
import kotlin.math.min
import kotlin.math.pow
import kotlin.math.roundToInt

import com.fynixar.smoothdualcam.SmoothGlRenderer

class Camera2Controller(
    private val context: Context,
    private val listener: Listener
) {

    enum class Lens {
        WIDE,
        ULTRAWIDE
    }

    enum class OperatingMode {
        DETECTING,
        DUAL_ISP_INSTANT,
        FAST_HOT_SWAP
    }

    /**
     * Snapshot of the CameraCharacteristics and applied preview configuration for
     * one physical camera. Null fields mean the platform did not expose that item.
     */
    data class LensReport(
        val lens: Lens,
        val cameraId: String?,
        val focalLengthsMm: List<Float>?,
        val focalLengthUsedMm: Float?,
        val physicalSizeMm: SizeF?,
        val activeArray: Rect?,
        val sensorOrientation: Int?,
        val sensorTimestampSource: Int?,
        val rollingShutterSkewInResultKeys: Boolean?,
        val exposureTimeInResultKeys: Boolean?,
        val frameDurationInResultKeys: Boolean?,
        val previewStreamSize: Size?,
        val previewFpsRange: Range<Int>?,
        val previewCropRect: Rect?,
        val halfFovPortraitXRad: Float?,
        val halfFovPortraitYRad: Float?,
        val controlVideoStabilizationMode: Int?,
        val lensOpticalStabilizationMode: Int?,
        val controlVideoStabilizationAvailable: List<Int>?,
        val hasOpticalStabilization: Boolean?,
        val lensOpticalStabilizationAvailable: List<Int>?
    )

    interface Listener {
        fun onLensesDetected(wideId: String, ultrawideId: String?)
        fun onOperatingModeChanged(mode: OperatingMode, streamSize: Size)
        fun onStreamSizeChanged(streamSize: Size)
        fun onCameraSessionArmed(lens: Lens, cameraId: String, sensorOrientation: Int)
        fun onLensCapabilitiesReady(
            lens: Lens,
            minFocusDistance: Float,
            exposureRangeNs: Range<Long>?,
            isoRange: Range<Int>?
        )
        fun onWideFocusDistanceChanged(focusDiopters: Float)
        fun onCameraFrameIspZoom(
            lens: Lens,
            sensorTimestampNs: Long,
            zoomRatio: Float,
            confirmed: Boolean
        )
        fun onCameraCaptureTiming(
            lens: Lens,
            sensorTimestampNs: Long,
            rollingShutterSkewNs: Long,
            exposureTimeNs: Long,
            frameDurationNs: Long
        )
        fun onCameraError(message: String)
    }

    private enum class StillCapturePhase {
        WAITING_OTHER_CLOSE,
        WAITING_STILL_SESSION,
        WAITING_PREVIEW_SETTLE,
        WAITING_JPEG_BUFFER
    }

    private class StillCaptureState(
        val targetLens: Lens,
        val callback: (ByteArray?, Int, Float) -> Unit,
        val timeoutRunnable: Runnable
    ) {
        var phase: StillCapturePhase = StillCapturePhase.WAITING_OTHER_CLOSE
        var settledFrames: Int = 0
        var appliedIspZoom: Float = 1.0f
        val completed = AtomicBoolean(false)
    }

    private class CameraSlot(val lens: Lens) {
        var cameraId: String? = null
        var surface: Surface? = null
        var jpegImageReader: ImageReader? = null
        var jpegSize: Size? = null
        var stillJpegArmed: Boolean = false
        var device: CameraDevice? = null
        var session: CameraCaptureSession? = null
        var characteristics: CameraCharacteristics? = null
        var sensorOrientation: Int = 90
        var isOpening: Boolean = false
        var isClosing: Boolean = false
        var isStreaming: Boolean = false
        var streamingSignaled: Boolean = false
        var aeRegions: Array<MeteringRectangle>? = null
        var afRegions: Array<MeteringRectangle>? = null
        var captureCallback: CameraCaptureSession.CaptureCallback? = null
        @Volatile
        var appliedVideoStabilizationMode: Int? = null
        @Volatile
        var appliedOpticalStabilizationMode: Int? = null

        // Latest AE metering result, used by the EIS exposure cap.
        var lastAeExposureNs: Long = -1L
        var lastAeIso: Int = -1

        // Sticky EIS exposure-cap state for this slot (ISO chosen to preserve brightness).
        var eisCapIso: Int = 0

        fun isBusyOrOpen(): Boolean = device != null || isOpening || isClosing
    }

    private val cameraManager: CameraManager =
        context.getSystemService(Context.CAMERA_SERVICE) as CameraManager

    private var backgroundThread: HandlerThread? = null
    private var backgroundHandler: Handler? = null

    private val wideSlot = CameraSlot(Lens.WIDE)
    private val ultraSlot = CameraSlot(Lens.ULTRAWIDE)

    private var isStarted = false
    private var pendingStartAfterClose = false
    private var operatingMode = OperatingMode.DETECTING
    private var preferredStreamSize: Size = SIZE_1080P
    private var currentStreamSize: Size = SIZE_1080P
    private var targetFps: Int = DEFAULT_FPS
    private var triedDual720pFallback = false

    @Volatile
    private var captureTimingEnabled = false

    // When EIS is ON, per-frame CaptureResult timing is forwarded outside LOG too,
    // so the renderer gets the real exposure/skew instead of static fallbacks.
    @Volatile
    private var eisEnabledForCaptureTiming = true

    /** Enables forwarding of per-frame CaptureResult timing values to the listener. */
    fun setCaptureTimingEnabled(enabled: Boolean) {
        captureTimingEnabled = enabled
    }

    /** Called when the EIS UI toggle changes; keeps non-LOG timing available while ON. */
    fun setEisCaptureTimingEnabled(enabled: Boolean) {
        eisEnabledForCaptureTiming = enabled
    }

    @Volatile
    private var currentZoomForIsp: Float = SmoothGlRenderer.DEFAULT_ZOOM
    @Volatile
    private var targetZoomHintForIsp: Float = SmoothGlRenderer.DEFAULT_ZOOM
    @Volatile
    private var lastNotifiedWideActiveIsp: Boolean = true
    @Volatile
    private var lastNotifiedUltraActiveIsp: Boolean = false
    private var appliedWideActiveIsp: Boolean = true
    private var appliedUltraActiveIsp: Boolean = false
    @Volatile
    private var appliedWideIspZoom: Float = 1.0f
    private var appliedUltraIspZoom: Float = 1.0f

    fun getAppliedWideIspZoom(): Float = appliedWideIspZoom

    private fun logZoomAnim(message: String) {
        if (SmoothGlRenderer.ENABLE_ZOOM_ANIM_LOG) {
            Log.d(SmoothGlRenderer.ZOOM_ANIM_LOG_TAG, message)
        }
    }

    private fun fmtZoom(value: Float): String = String.format(Locale.US, "%.3f", value)

    @Volatile
    private var isCalibrationModeActive: Boolean = false
    @Volatile
    private var ultraSafeIspMaxScale: Float = 1.50f

    @Volatile
    private var lastZoomInputUptimeMs: Long = 0L
    @Volatile
    private var lastHeavyZoomRequestUptimeMs: Long = 0L
    @Volatile
    private var lastDispatchedZoomTarget: Float = SmoothGlRenderer.DEFAULT_ZOOM
    @Volatile
    var isUserDraggingZoom: Boolean = false
        private set
    private var pendingZoomThrottleRunnable: Runnable? = null
    @Volatile
    private var isPresetZoomAnimating: Boolean = false
    @Volatile
    private var presetAnimationDurationMs: Long = PRESET_ANIM_DURATION_DEFAULT_MS
    private var hasPendingZoomSettle: Boolean = false

    // Animation generation tokens shared with SmoothGlRenderer so stale callbacks/timers
    // from an earlier zoom animation become strict no-ops.
    private val zoomAnimLock = Any()
    @Volatile
    private var latestAnimationGeneration: Long = 0L
    @Volatile
    private var activePresetGeneration: Long = -1L
    @Volatile
    private var lastSettledGeneration: Long = -1L
    // Single pending settle/fallback timer, always tagged with the generation that scheduled it.
    private var pendingSettleTimer: Runnable? = null
    private var pendingSettleTimerGeneration: Long = -1L
    private var pendingSettleToken: Long = 0L
    // Target of the preset animation currently/last started; used to reject stray settle callbacks.
    private var currentPresetTargetZoom: Float = SmoothGlRenderer.DEFAULT_ZOOM
    // 650 ms idle grace before raising Wide ISP crop above 1.0x after settlement.
    private var pendingWideIspRaiseRunnable: Runnable? = null
    private var pendingWideIspRaiseGeneration: Long = -1L
    private var pendingWideIspRaiseToken: Long = 0L

    @Volatile
    private var hotSwapActiveLens: Lens = Lens.WIDE
    private var hotSwapPendingLens: Lens? = null
    private var hotSwapRetryCount = 0
    private var stopLatch: CountDownLatch? = null

    private var pendingStillCapture: StillCaptureState? = null

    // FPS Boost is permanently disabled. The feature was removed from the UI; this
    // constant keeps every read site on the OFF path and ignores any legacy state.
    @Volatile
    var fpsBoostEnabled: Boolean = false
        private set

    // "Mode hemat daya": when ON, the passive lens is powered down after the idle
    // timer; when OFF, both lenses stay fully standby (no automatic low-load).
    @Volatile
    var powerSaveModeEnabled: Boolean = true
        private set

    // Mirrors the EIS UI toggle; used to enable the adaptive exposure cap during video.
    @Volatile
    var eisCaptureEnabled: Boolean = true
        private set

    @Volatile
    var isPhotoModeActive: Boolean = false
        private set

    @Volatile
    var isRecordingActive: Boolean = false
        private set

    @Volatile
    var manualFocusDistance: Float? = null
        private set

    // Automatic Adaptive Lens Load Manager State
    @Volatile
    private var isPassiveLensInStandby: Boolean = false

    @Volatile
    private var isPassiveLensWakingUp: Boolean = false

    @Volatile
    private var passiveLensInStandbyType: Lens? = null

    private var idleTimerRunnable: Runnable? = null
    private var wakeUpTimerRunnable: Runnable? = null
    private var cooldownTimerRunnable: Runnable? = null

    @Volatile
    var manualExposureTimeNs: Long? = null
        private set

    @Volatile
    var manualIso: Int? = null
        private set

    @Volatile
    var manualWbKelvin: Int? = null
        private set

    @Volatile
    var isTorchEnabled: Boolean = false
        private set

    @Volatile
    var targetEvStops: Float = 0.0f
        private set

    /** Last metered exposure value (EV) from AE auto mode.
     *  Computed as exposureTimeNs * sensitivity. Used for Shutter/ISO priority modes. */
    @Volatile
    var lastMeteredEv: Long = 0L
        private set

    // Action Mode (extreme stabilization with Ultrawide crop)
    @Volatile
    var isActionModeEnabled: Boolean = false
        private set

    /** Zoom target saved before Action Mode was enabled; restored on exit. */
    @Volatile
    var zoomBeforeActionMode: Float = 1.0f
        private set

    /** Internal flag to block Wide slot opening during Action Mode. */
    @Volatile
    private var isActionModeBlockingWide: Boolean = false

    @Volatile
    private var focusDiopterSink: ((Float) -> Unit)? = null

    /** Aliran diopter fokus Wide langsung ke renderer (Foto, Video, dan Kalibrasi). */
    fun setFocusDiopterSink(sink: ((Float) -> Unit)?) {
        focusDiopterSink = sink
    }

    @Volatile
    var wideCameraId: String = WIDE_CAMERA_ID
        private set

    @Volatile
    var ultrawideCameraId: String? = null
        private set

    fun detectLenses(): String? {
        wideCameraId = WIDE_CAMERA_ID
        var bestId: String? = null
        var bestFocal = Float.MAX_VALUE

        for (candidateId in ULTRAWIDE_PROBE_IDS) {
            try {
                val chars = cameraManager.getCameraCharacteristics(candidateId)
                val facing = chars.get(CameraCharacteristics.LENS_FACING)
                if (facing != CameraCharacteristics.LENS_FACING_BACK) continue

                val minFocal = chars.get(CameraCharacteristics.LENS_INFO_AVAILABLE_FOCAL_LENGTHS)
                    ?.minOrNull() ?: continue

                Log.i(TAG, "Probed back camera ID $candidateId -> focalLength=${minFocal}mm")
                if (minFocal < bestFocal) {
                    bestFocal = minFocal
                    bestId = candidateId
                }
            } catch (e: Exception) {
                Log.d(TAG, "Probe ID $candidateId unavailable: ${e.message}")
            }
        }

        ultrawideCameraId = bestId
        listener.onLensesDetected(wideCameraId, ultrawideCameraId)
        return bestId
    }

    fun start(
        wideSurface: Surface,
        ultraSurface: Surface,
        initialLens: Lens,
        initialZoom: Float = if (initialLens == Lens.ULTRAWIDE) 0.6f else SmoothGlRenderer.DEFAULT_ZOOM,
        streamSize: Size = preferredStreamSize,
        fps: Int = targetFps
    ) {
        preferredStreamSize = streamSize
        targetFps = fps
        startBackgroundThread()
        val handler = backgroundHandler ?: return
        handler.post {
            wideSlot.surface = wideSurface
            wideSlot.cameraId = wideCameraId
            ultraSlot.surface = ultraSurface
            ultraSlot.cameraId = ultrawideCameraId

            currentZoomForIsp = initialZoom
            targetZoomHintForIsp = initialZoom
            appliedWideActiveIsp = initialZoom >= 1.0f
            appliedUltraActiveIsp = initialZoom < 1.0f
            appliedWideIspZoom = computeDesiredWideIspZoom(initialZoom, initialZoom)
            appliedUltraIspZoom = computeDesiredUltraIspZoom()
            lastNotifiedWideActiveIsp = appliedWideActiveIsp
            lastNotifiedUltraActiveIsp = appliedUltraActiveIsp

            isStarted = true
            triedDual720pFallback = (preferredStreamSize == SIZE_720P)
            hotSwapPendingLens = null
            hotSwapRetryCount = 0
            hotSwapActiveLens = if (ultrawideCameraId != null) initialLens else Lens.WIDE

            if (wideSlot.isClosing || ultraSlot.isClosing) {
                pendingStartAfterClose = true
                return@post
            }
            pendingStartAfterClose = false

            if (ultrawideCameraId == null) {
                switchToFastHotSwapMode(targetLens = Lens.WIDE, reason = "No ultrawide sensor")
                return@post
            }

            // Try Mode 1: Dual Concurrent Stream at 4:3 (Photo) or chosen 16:9 resolution (Video)
            operatingMode = OperatingMode.DETECTING
            wideSlot.stillJpegArmed = false
            ultraSlot.stillJpegArmed = false
            currentStreamSize = if (isPhotoModeActive || isCalibrationModeActive) {
                SIZE_PHOTO_4_3
            } else {
                preferredStreamSize
            }
            listener.onStreamSizeChanged(currentStreamSize)
            listener.onOperatingModeChanged(operatingMode, currentStreamSize)

            // Open first sensor: Ultrawide directly if Action Mode is active at launch, else Wide.
            if (isActionModeEnabled && ultrawideCameraId != null) {
                isActionModeBlockingWide = true
                hotSwapActiveLens = Lens.ULTRAWIDE
                if (!ultraSlot.isBusyOrOpen()) {
                    openSlot(ultraSlot)
                }
            } else {
                isActionModeBlockingWide = false
                if (!wideSlot.isBusyOrOpen()) {
                    openSlot(wideSlot)
                }
            }
        }
    }

    fun setPowerSaveModeEnabled(enabled: Boolean) {
        powerSaveModeEnabled = enabled
        val handler = backgroundHandler ?: return
        handler.post {
            if (!enabled) {
                // Stop every power timer and bring any sleeping lens back to full standby.
                cancelAllPowerTimersLocked()
                val sleepingLens = passiveLensInStandbyType
                val wasSleeping = isPassiveLensInStandby
                isPassiveLensInStandby = false
                isPassiveLensWakingUp = false
                passiveLensInStandbyType = null
                if (wasSleeping && sleepingLens != null && isStarted) {
                    restorePassiveLensFromStandbyLocked(sleepingLens)
                }
            } else if (isStarted) {
                // Re-arm the idle timer only when power saving is enabled.
                startIdleTimerLocked()
            }
        }
    }

    fun setEisCaptureEnabled(enabled: Boolean) {
        if (eisCaptureEnabled == enabled) return
        eisCaptureEnabled = enabled
        if (!enabled) {
            wideSlot.eisCapIso = 0
            ultraSlot.eisCapIso = 0
        }
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted) return@post
            if (wideSlot.device != null && wideSlot.session != null && !wideSlot.isClosing) {
                updateRepeatingRequest(wideSlot)
            }
            if (ultraSlot.device != null && ultraSlot.session != null && !ultraSlot.isClosing) {
                updateRepeatingRequest(ultraSlot)
            }
        }
    }

    fun setActionModeEnabled(enabled: Boolean, zoomOverride: Float? = null) {
        if (isActionModeEnabled == enabled) return
        val handler = backgroundHandler
        if (handler == null) {
            isActionModeEnabled = enabled
            isActionModeBlockingWide = enabled
            if (zoomOverride != null) {
                zoomBeforeActionMode = zoomOverride
            }
            return
        }
        handler.post {
            if (!isStarted) {
                isActionModeEnabled = enabled
                isActionModeBlockingWide = enabled
                if (zoomOverride != null) {
                    zoomBeforeActionMode = zoomOverride
                }
                return@post
            }

            if (enabled) {
                // Save zoom before entering Action Mode
                zoomBeforeActionMode = (zoomOverride ?: currentZoomForIsp).coerceIn(
                    if (ultrawideCameraId != null) SmoothGlRenderer.MIN_ZOOM else 1.0f,
                    SmoothGlRenderer.MAX_VIDEO_ZOOM
                )

                // Cancel any pending timers that might disturb lens state
                cancelAllPowerTimersLocked()
                isPassiveLensInStandby = false
                isPassiveLensWakingUp = false
                passiveLensInStandbyType = null
                isActionModeEnabled = true

                // Force target lens to Ultrawide
                hotSwapActiveLens = Lens.ULTRAWIDE
                hotSwapPendingLens = null
                hotSwapRetryCount = 0

                // Lock ISP target state to Ultrawide
                currentZoomForIsp = MIN_ULTRA_ZOOM
                targetZoomHintForIsp = MIN_ULTRA_ZOOM
                appliedWideActiveIsp = false
                appliedUltraActiveIsp = true
                appliedWideIspZoom = 1.0f
                appliedUltraIspZoom = 1.0f
                lastNotifiedWideActiveIsp = false
                lastNotifiedUltraActiveIsp = true

                if (operatingMode == OperatingMode.FAST_HOT_SWAP &&
                    wideSlot.isBusyOrOpen() &&
                    !ultraSlot.isBusyOrOpen()
                ) {
                    // Single-ISP hardware cannot open ultraSlot while wideSlot is open
                    isActionModeBlockingWide = true
                    performHotSwapLocked(Lens.ULTRAWIDE)
                } else {
                    // Dual-ISP / Detecting: keep wideSlot streaming until stUltra delivers
                    // its first valid frame (onActionModeUltraFrameReady), so preview never freezes!
                    isActionModeBlockingWide = false
                    if (ultraSlot.device == null && !ultraSlot.isOpening) {
                        openSlot(ultraSlot)
                    } else if (ultraSlot.device != null && ultraSlot.session == null && !ultraSlot.isClosing) {
                        createPreviewSession(ultraSlot)
                    } else if (ultraSlot.device != null && ultraSlot.session != null && !ultraSlot.isClosing) {
                        updateRepeatingRequest(ultraSlot)
                    }
                }
            } else {
                // Action Mode OFF: Unblock Wide slot FIRST so requests build with Action Mode OFF
                isActionModeEnabled = false
                isActionModeBlockingWide = false

                val restoredZoom = (zoomOverride ?: zoomBeforeActionMode).coerceIn(
                    if (ultrawideCameraId != null) SmoothGlRenderer.MIN_ZOOM else 1.0f,
                    SmoothGlRenderer.MAX_VIDEO_ZOOM
                )
                currentZoomForIsp = restoredZoom
                targetZoomHintForIsp = restoredZoom
                appliedWideActiveIsp = restoredZoom >= 1.0f
                appliedUltraActiveIsp = isUltraIspWarmNeeded(restoredZoom, restoredZoom)
                appliedWideIspZoom = computeDesiredWideIspZoom(restoredZoom, restoredZoom)
                appliedUltraIspZoom = computeDesiredUltraIspZoom()
                lastNotifiedWideActiveIsp = appliedWideActiveIsp
                lastNotifiedUltraActiveIsp = appliedUltraActiveIsp

                if (restoredZoom >= 1.0f) {
                    hotSwapActiveLens = Lens.WIDE
                    if (operatingMode == OperatingMode.FAST_HOT_SWAP && ultraSlot.isBusyOrOpen()) {
                        performHotSwapLocked(Lens.WIDE)
                    } else {
                        if (wideSlot.device == null && !wideSlot.isOpening) {
                            openSlot(wideSlot)
                        } else if (wideSlot.device != null && wideSlot.session == null && !wideSlot.isClosing) {
                            createPreviewSession(wideSlot)
                        } else if (wideSlot.device != null && wideSlot.session != null && !wideSlot.isClosing) {
                            updateRepeatingRequest(wideSlot)
                        }
                        if (ultraSlot.device != null && ultraSlot.session != null && !ultraSlot.isClosing) {
                            updateRepeatingRequest(ultraSlot)
                        }
                    }
                } else {
                    hotSwapActiveLens = Lens.ULTRAWIDE
                    if (ultraSlot.device == null && !ultraSlot.isOpening) {
                        openSlot(ultraSlot)
                    } else if (ultraSlot.device != null && ultraSlot.session == null && !ultraSlot.isClosing) {
                        createPreviewSession(ultraSlot)
                    } else if (ultraSlot.device != null && ultraSlot.session != null && !ultraSlot.isClosing) {
                        updateRepeatingRequest(ultraSlot)
                    }
                    if (!powerSaveModeEnabled &&
                        operatingMode != OperatingMode.FAST_HOT_SWAP &&
                        wideSlot.device == null && !wideSlot.isOpening
                    ) {
                        openSlot(wideSlot)
                    }
                }

                cancelAllPowerTimersLocked()
                if (powerSaveModeEnabled) {
                    startIdleTimerLocked()
                } else {
                    isPassiveLensInStandby = false
                    passiveLensInStandbyType = null
                }
            }
        }
    }

    /**
     * Called once SmoothGlRenderer receives the first fresh valid stUltra frame after
     * Action Mode is turned ON. Safely closes wideSlot and locks it closed.
     */
    fun onActionModeUltraFrameReady() {
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted || !isActionModeEnabled) return@post
            isActionModeBlockingWide = true
            if (wideSlot.device != null && !wideSlot.isClosing) {
                closeSlotFast(wideSlot)
            }
        }
    }

    fun setActionModeActive(active: Boolean, zoomOverride: Float? = null) =
        setActionModeEnabled(active, zoomOverride)

    fun setCalibrationMode(enabled: Boolean) {
        isCalibrationModeActive = enabled
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted) {
                applyZoomIspTransitionsLocked()
                return@post
            }
            val targetSize = if (enabled || isPhotoModeActive) {
                SIZE_PHOTO_4_3
            } else {
                preferredStreamSize
            }
            if (currentStreamSize != targetSize) {
                currentStreamSize = targetSize
                triedDual720pFallback = (!enabled && !isPhotoModeActive && preferredStreamSize == SIZE_720P)
                reopenActiveSessionsLocked()
            } else {
                applyZoomIspTransitionsLocked()
            }
        }
    }

    fun updateCalibrationConstraints(calibration: ParallaxCalibration) {
        val maxOffset = maxOf(
            abs(calibration.farOffsetX),
            abs(calibration.farOffsetY),
            abs(calibration.nearOffsetX),
            abs(calibration.nearOffsetY)
        )
        val minScale = min(calibration.farScale, calibration.nearScale).coerceAtLeast(1.0f)
        // Reserve edge margin in Ultrawide ISP crop so GL parallax offset shifting never clamps
        ultraSafeIspMaxScale = (minScale / (1.0f + maxOffset)).coerceIn(1.0f, 1.85f)
        val handler = backgroundHandler ?: return
        handler.post {
            applyZoomIspTransitionsLocked()
        }
    }

    /**
     * Tracks whether the user's finger is actively dragging/flinging the zoom slider or pinch-zooming.
     * While true, passive lens standby/closing is deferred and passive lenses are pre-warmed so
     * crossing the 1.0x boundary during zoom-out is instantaneous and stutter-free.
     */
    private fun cancelPendingSettleTimer() {
        val handler = backgroundHandler ?: return
        synchronized(zoomAnimLock) {
            cancelPendingSettleTimerLocked(handler)
        }
    }

    private fun cancelWideIspRaiseLocked(handler: Handler?) {
        pendingWideIspRaiseRunnable?.let { runnable -> handler?.removeCallbacks(runnable) }
        pendingWideIspRaiseRunnable = null
        pendingWideIspRaiseGeneration = -1L
        pendingWideIspRaiseToken++
    }

    private fun cancelWideIspRaise() {
        val handler = backgroundHandler
        synchronized(zoomAnimLock) {
            cancelWideIspRaiseLocked(handler)
        }
    }

    private fun scheduleWideIspRaiseLocked(handler: Handler, generation: Long) {
        cancelWideIspRaiseLocked(handler)
        val token = pendingWideIspRaiseToken
        val runnable = Runnable {
            synchronized(zoomAnimLock) {
                if (pendingWideIspRaiseToken != token) {
                    logZoomAnim(
                        "event=ispRaiseIgnored gen=$generation reason=staleToken"
                    )
                    return@Runnable
                }
                pendingWideIspRaiseRunnable = null
                pendingWideIspRaiseGeneration = -1L
                if (isPresetZoomAnimating || isUserDraggingZoom ||
                    generation < latestAnimationGeneration ||
                    lastSettledGeneration != generation
                ) {
                    logZoomAnim(
                        "event=ispRaiseIgnored gen=$generation reason=notIdle " +
                            "presetAnim=$isPresetZoomAnimating dragging=$isUserDraggingZoom " +
                            "latest=$latestAnimationGeneration settled=$lastSettledGeneration"
                    )
                    return@Runnable
                }
            }
            if (!isStarted || isActionModeEnabled || isActionModeBlockingWide) return@Runnable
            logZoomAnim(
                "event=ispRaiseApply gen=$generation delayMs=$WIDE_ISP_RAISE_GRACE_MS " +
                    "appliedWideIsp=${fmtZoom(appliedWideIspZoom)}"
            )
            applyZoomIspTransitionsLocked(deferWideIspRaise = false)
        }
        pendingWideIspRaiseRunnable = runnable
        pendingWideIspRaiseGeneration = generation
        handler.postDelayed(runnable, WIDE_ISP_RAISE_GRACE_MS)
    }

    private fun cancelPendingSettleTimerLocked(handler: Handler) {
        pendingSettleTimer?.let { handler.removeCallbacks(it) }
        pendingSettleTimer = null
        pendingSettleTimerGeneration = -1L
        pendingSettleToken++
    }

    private fun scheduleZoomSettleTimer(
        handler: Handler,
        generation: Long,
        delayMs: Long,
        presetFallback: Boolean
    ) {
        synchronized(zoomAnimLock) {
            cancelPendingSettleTimerLocked(handler)
            pendingSettleTimerGeneration = generation
            val token = pendingSettleToken
            val runnable = Runnable {
                synchronized(zoomAnimLock) {
                    if (pendingSettleToken != token) {
                        logZoomAnim(
                            "event=settleTimerIgnored gen=$generation reason=staleToken " +
                                "presetFallback=$presetFallback"
                        )
                        return@Runnable
                    }
                    pendingSettleTimer = null
                    pendingSettleTimerGeneration = -1L
                }
                if (presetFallback) {
                    onPresetFallbackFired(generation)
                } else {
                    onManualSettleTimerFired(generation)
                }
            }
            pendingSettleTimer = runnable
            handler.postDelayed(runnable, delayMs)
        }
    }

    private fun onPresetFallbackFired(generation: Long) {
        if (isUserDraggingZoom) {
            // Drag start cancels preset state; never settle while dragging.
            synchronized(zoomAnimLock) {
                hasPendingZoomSettle = true
            }
            return
        }
        val zoomForLog: Float
        synchronized(zoomAnimLock) {
            if (!isPresetZoomAnimating || activePresetGeneration != generation) {
                logZoomAnim(
                    "event=fallbackIgnored gen=$generation activeGen=$activePresetGeneration " +
                        "presetAnim=$isPresetZoomAnimating reason=staleGeneration"
                )
                return
            }
            if (lastSettledGeneration == generation) {
                logZoomAnim(
                    "event=fallbackIgnored gen=$generation reason=alreadySettled"
                )
                return
            }
            zoomForLog = currentPresetTargetZoom
        }
        logZoomAnim(
            "event=fallbackSettled gen=$generation reason=timeout " +
                "zoom=${fmtZoom(zoomForLog)}"
        )
        claimAndApplySettlement(zoomForLog, generation, "fallbackSettled")
    }

    private fun onManualSettleTimerFired(generation: Long) {
        if (isUserDraggingZoom || isPresetZoomAnimating) {
            synchronized(zoomAnimLock) {
                hasPendingZoomSettle = true
            }
            return
        }
        val zoom: Float
        synchronized(zoomAnimLock) {
            if (generation < latestAnimationGeneration) return
            if (lastSettledGeneration == generation) return
            if (!hasPendingZoomSettle) return
            zoom = currentZoomForIsp
        }
        logZoomAnim(
            "event=settled gen=$generation reason=manualTimer zoom=${fmtZoom(zoom)}"
        )
        claimAndApplySettlement(zoom, generation, "manualTimer")
    }

    private fun claimSettlementLocked(generation: Long, zoom: Float, source: String): Boolean {
        if (generation < latestAnimationGeneration) {
            logZoomAnim(
                "event=settleIgnored gen=$generation reason=stale " +
                    "latest=$latestAnimationGeneration source=$source"
            )
            return false
        }
        if (lastSettledGeneration == generation) {
            logZoomAnim(
                "event=settleIgnored gen=$generation reason=duplicate source=$source"
            )
            return false
        }
        if (isPresetZoomAnimating && activePresetGeneration != -1L) {
            if (generation != activePresetGeneration) {
                logZoomAnim(
                    "event=settleIgnored gen=$generation reason=genMismatch " +
                        "active=${activePresetGeneration} source=$source"
                )
                return false
            }
            if (abs(zoom - currentPresetTargetZoom) > PRESET_SETTLE_TARGET_EPSILON) {
                logZoomAnim(
                    "event=settleIgnored gen=$generation reason=targetMismatch " +
                        "zoom=${fmtZoom(zoom)} expected=${fmtZoom(currentPresetTargetZoom)} " +
                        "source=$source"
                )
                return false
            }
        }
        lastSettledGeneration = generation
        if (activePresetGeneration == generation) {
            activePresetGeneration = -1L
        }
        isPresetZoomAnimating = false
        hasPendingZoomSettle = false
        currentZoomForIsp = zoom
        targetZoomHintForIsp = zoom
        return true
    }

    private fun claimAndApplySettlement(zoom: Float, generation: Long, source: String) {
        val handler = backgroundHandler ?: return
        val claimed = synchronized(zoomAnimLock) {
            val ok = claimSettlementLocked(generation, zoom, source)
            if (ok) {
                cancelPendingSettleTimerLocked(handler)
            }
            ok
        }
        if (!claimed) return
        val apply = {
            val stillCurrent = synchronized(zoomAnimLock) {
                generation >= latestAnimationGeneration &&
                    lastSettledGeneration == generation
            }
            if (stillCurrent) {
                // Keep Wide ISP at <= current (1.0x after a preset animation), then raise
                // to the final crop bin only after a 650 ms idle grace period.
                applyZoomIspTransitionsLocked(deferWideIspRaise = true)
                synchronized(zoomAnimLock) {
                    if (generation >= latestAnimationGeneration &&
                        lastSettledGeneration == generation &&
                        !isPresetZoomAnimating && !isUserDraggingZoom
                    ) {
                        scheduleWideIspRaiseLocked(handler, generation)
                    }
                }
            } else {
                logZoomAnim(
                    "event=settleIgnored gen=$generation reason=newerGeneration " +
                        "latest=$latestAnimationGeneration source=$source"
                )
            }
        }
        if (Looper.myLooper() == handler.looper) {
            apply()
        } else {
            handler.post { apply() }
        }
    }

    fun setUserDraggingZoom(dragging: Boolean) {
        if (isUserDraggingZoom == dragging) return
        isUserDraggingZoom = dragging
        if (dragging) {
            // Cancel any pending settle/fallback timer and delayed ISP raise immediately.
            cancelPendingSettleTimer()
            cancelWideIspRaise()
        }
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted || isActionModeEnabled || isActionModeBlockingWide) return@post
            if (dragging) {
                synchronized(zoomAnimLock) {
                    hasPendingZoomSettle = true
                    if (isPresetZoomAnimating || activePresetGeneration != -1L) {
                        logZoomAnim(
                            "event=cancel gen=$latestAnimationGeneration reason=drag " +
                                "activeGen=$activePresetGeneration " +
                                "zoom=${fmtZoom(currentZoomForIsp)}"
                        )
                        activePresetGeneration = -1L
                        isPresetZoomAnimating = false
                        lastSettledGeneration = -1L
                    }
                    cancelPendingSettleTimerLocked(handler)
                    cancelWideIspRaiseLocked(handler)
                }
                cancelAllPowerTimersLocked()
                // Pre-wake passive lens if it was put into standby so crossing 1.0x has zero stall
                val standbyLens = passiveLensInStandbyType
                if (isPassiveLensInStandby && standbyLens != null && !isPassiveLensWakingUp) {
                    wakeUpPassiveLensLocked(standbyLens)
                }
            } else {
                if (powerSaveModeEnabled) {
                    startIdleTimerLocked()
                }
                // Always (re)schedule the settle pass after the drag ends; a previous
                // debounce may have fired and deferred itself while dragging.
                val shouldSchedule: Boolean
                synchronized(zoomAnimLock) {
                    shouldSchedule = !isPresetZoomAnimating
                    if (shouldSchedule) {
                        hasPendingZoomSettle = true
                    }
                }
                if (shouldSchedule) {
                    scheduleZoomSettleTimer(
                        handler,
                        latestAnimationGeneration,
                        ZOOM_SETTLE_DEBOUNCE_MS,
                        presetFallback = false
                    )
                }
            }
        }
    }

    /**
     * Cancels the active preset animation lifecycle when the renderer cancels it via drag/pinch.
     * Stale calls for an older generation are ignored.
     */
    fun cancelPresetAnimation(rendererGeneration: Long, reason: String) {
        val gen = rendererGeneration.coerceAtLeast(0L)
        var hadActive = false
        var previousActive = -1L
        synchronized(zoomAnimLock) {
            if (gen < latestAnimationGeneration) {
                logZoomAnim(
                    "event=cancelIgnored gen=$gen reason=stale " +
                        "latest=$latestAnimationGeneration cancelReason=$reason"
                )
                return
            }
            hadActive = isPresetZoomAnimating || activePresetGeneration != -1L
            previousActive = activePresetGeneration
            latestAnimationGeneration = gen
            activePresetGeneration = -1L
            isPresetZoomAnimating = false
            lastSettledGeneration = -1L
            hasPendingZoomSettle = false
        }
        cancelPendingSettleTimer()
        cancelWideIspRaise()
        if (hadActive) {
            logZoomAnim(
                "event=cancel gen=$gen reason=$reason previousGen=$previousActive"
            )
        }
        val handler = backgroundHandler ?: return
        handler.post {
            pendingZoomThrottleRunnable?.let {
                handler.removeCallbacks(it)
                pendingZoomThrottleRunnable = null
            }
        }
    }

    /**
     * Records target zoom while an animation or touch gesture is active without interrupting CamX
     * with mid-transition setRepeatingRequest() calls unless zooming out below the active ISP crop
     * or crossing to a cold/standby lens. Throttled to >= 48 ms during continuous dragging so
     * Camera2 capture requests never stall the GL zoom scale.
     */
    /** Keeps the preset settle fallback safely above the user-selected animation duration. */
    fun setPresetAnimationDurationMs(durationMs: Long) {
        presetAnimationDurationMs = durationMs.coerceIn(
            PRESET_ANIM_DURATION_MIN_MS,
            PRESET_ANIM_DURATION_MAX_MS
        )
    }

    fun onZoomTargetChanged(
        targetZoom: Float,
        isPresetAnimation: Boolean = false,
        animationDurationMs: Long? = null,
        animationGeneration: Long = -1L
    ) {
        targetZoomHintForIsp = targetZoom
        val nowMs = SystemClock.uptimeMillis()
        lastZoomInputUptimeMs = nowMs
        val gen = if (animationGeneration > 0L) animationGeneration else latestAnimationGeneration
        if (isPresetAnimation) {
            synchronized(zoomAnimLock) {
                if (gen < latestAnimationGeneration) {
                    logZoomAnim(
                        "event=targetIgnored gen=$gen latest=$latestAnimationGeneration " +
                            "reason=stalePresetTarget target=${fmtZoom(targetZoom)}"
                    )
                    return
                }
                latestAnimationGeneration = gen
                activePresetGeneration = gen
                currentPresetTargetZoom = targetZoom
                if (lastSettledGeneration == gen) {
                    lastSettledGeneration = -1L
                }
                isPresetZoomAnimating = true
                cancelWideIspRaiseLocked(backgroundHandler)
            }
            // A new preset supersedes any old fallback/debounce timer immediately.
            cancelPendingSettleTimer()
        } else {
            synchronized(zoomAnimLock) {
                if (gen > latestAnimationGeneration) {
                    latestAnimationGeneration = gen
                }
                if (isPresetZoomAnimating || activePresetGeneration != -1L) {
                    logZoomAnim(
                        "event=cancel gen=$gen reason=manualTarget " +
                            "previousGen=$activePresetGeneration zoom=${fmtZoom(targetZoom)}"
                    )
                    activePresetGeneration = -1L
                    isPresetZoomAnimating = false
                    lastSettledGeneration = -1L
                    hasPendingZoomSettle = false
                }
                cancelWideIspRaiseLocked(backgroundHandler)
            }
            cancelPendingSettleTimer()
        }
        val handler = backgroundHandler ?: return
        if (isActionModeEnabled) return

        val effectiveAnimationDurationMs = if (isPresetAnimation && animationDurationMs != null) {
            animationDurationMs.coerceIn(
                PRESET_SCALED_DURATION_MIN_MS,
                PRESET_SCALED_DURATION_MAX_MS
            )
        } else {
            presetAnimationDurationMs
        }

        val crossedBoundary = (targetZoom < 1.0f) != (lastDispatchedZoomTarget < 1.0f)
        val elapsedSinceLast = nowMs - lastHeavyZoomRequestUptimeMs
        if (!isPresetAnimation && !crossedBoundary && elapsedSinceLast < ZOOM_REQUEST_THROTTLE_MS) {
            if (pendingZoomThrottleRunnable == null) {
                val runnable = Runnable {
                    pendingZoomThrottleRunnable = null
                    dispatchZoomTargetLocked(
                        targetZoomHintForIsp,
                        isPresetAnimation = false,
                        animationGeneration = latestAnimationGeneration
                    )
                }
                pendingZoomThrottleRunnable = runnable
                handler.postDelayed(runnable, (ZOOM_REQUEST_THROTTLE_MS - elapsedSinceLast).coerceAtLeast(8L))
            }
            return
        }

        pendingZoomThrottleRunnable?.let {
            handler.removeCallbacks(it)
            pendingZoomThrottleRunnable = null
        }
        handler.post {
            dispatchZoomTargetLocked(
                targetZoomHintForIsp,
                isPresetAnimation,
                effectiveAnimationDurationMs,
                gen
            )
        }
    }

    private fun dispatchZoomTargetLocked(
        targetZoom: Float,
        isPresetAnimation: Boolean,
        animationDurationMs: Long = presetAnimationDurationMs,
        animationGeneration: Long = latestAnimationGeneration
    ) {
        val handler = backgroundHandler ?: return
        val gen = animationGeneration
        synchronized(zoomAnimLock) {
            if (gen < latestAnimationGeneration) {
                logZoomAnim(
                    "event=dispatchIgnored gen=$gen latest=$latestAnimationGeneration " +
                        "reason=staleTarget target=${fmtZoom(targetZoom)}"
                )
                return
            }
            if (lastSettledGeneration == gen) {
                logZoomAnim(
                    "event=dispatchIgnored gen=$gen reason=alreadySettled " +
                        "target=${fmtZoom(targetZoom)}"
                )
                return
            }
        }
        targetZoomHintForIsp = targetZoom
        if (isPresetAnimation) {
            synchronized(zoomAnimLock) {
                if (gen != latestAnimationGeneration) return
                activePresetGeneration = gen
                currentPresetTargetZoom = targetZoom
                isPresetZoomAnimating = true
            }
        }
        if (isActionModeEnabled) {
            return
        }
        lastHeavyZoomRequestUptimeMs = SystemClock.uptimeMillis()
        lastDispatchedZoomTarget = targetZoom

        prepareImmediateIspForTargetLocked(targetZoom, isPresetAnimation)
        if (isPresetAnimation && targetZoom < 1.0f) {
            // Prime Ultrawide at animation start so it is ready before the rendered zoom
            // reaches 1.0x during a far zoom-out (e.g. 4x -> 0.6x).
            primeUltrawideForPresetZoomOutLocked(targetZoom)
        }
        handleLensPowerOnZoomLocked(targetZoom)

        val armRejectReason: String? = synchronized(zoomAnimLock) {
            when {
                gen != latestAnimationGeneration -> "staleGeneration"
                lastSettledGeneration == gen -> "alreadySettled"
                isPresetAnimation &&
                    (!isPresetZoomAnimating || activePresetGeneration != gen) ->
                    "presetInactive"
                else -> null
            }.also { reason ->
                if (reason == null) {
                    hasPendingZoomSettle = true
                } else {
                    logZoomAnim(
                        "event=fallbackArmedIgnored gen=$gen latest=$latestAnimationGeneration " +
                            "settled=$lastSettledGeneration activeGen=$activePresetGeneration " +
                            "presetAnim=$isPresetZoomAnimating reason=$reason " +
                            "target=${fmtZoom(targetZoom)}"
                    )
                }
            }
        }
        if (armRejectReason != null) return
        val delayMs = if (isPresetAnimation) {
            maxOf(PRESET_SETTLE_FALLBACK_MS, animationDurationMs + PRESET_SETTLE_MARGIN_MS)
        } else {
            ZOOM_SETTLE_DEBOUNCE_MS
        }
        scheduleZoomSettleTimer(
            handler,
            gen,
            delayMs,
            presetFallback = isPresetAnimation
        )
        if (isPresetAnimation) {
            logZoomAnim(
                "event=fallbackArmed gen=$gen delayMs=$delayMs animMs=$animationDurationMs " +
                    "target=${fmtZoom(targetZoom)} appliedWideIsp=${fmtZoom(appliedWideIspZoom)}"
            )
        }
    }

    private fun primeUltrawideForPresetZoomOutLocked(targetZoom: Float) {
        if (isActionModeEnabled || isActionModeBlockingWide) return
        if (targetZoom >= 1.0f) return
        cancelCooldownTimerLocked()
        if (isPassiveLensInStandby && passiveLensInStandbyType == Lens.ULTRAWIDE &&
            !isPassiveLensWakingUp
        ) {
            logZoomAnim(
                "event=primeUltra lens=ULTRAWIDE reason=presetZoomOut " +
                    "target=${fmtZoom(targetZoom)} current=${fmtZoom(currentZoomForIsp)}"
            )
            wakeUpPassiveLensLocked(Lens.ULTRAWIDE)
        }
    }

    private fun handleLensPowerOnZoomLocked(targetZoom: Float) {
        // In Action Mode, ignore all lens power management (locked to Ultrawide)
        if (isActionModeEnabled || isActionModeBlockingWide) return

        val targetIsUltra = targetZoom < 1.0f
        val currentIsUltra = currentZoomForIsp < 1.0f

        // Check if we're crossing the 1.0x boundary
        if (targetIsUltra != currentIsUltra) {
            val targetLens = if (targetIsUltra) Lens.ULTRAWIDE else Lens.WIDE

            // If target lens is in standby, start wake-up preparation
            if (isPassiveLensInStandby && passiveLensInStandbyType == targetLens) {
                if (!isPassiveLensWakingUp) {
                    cancelCooldownTimerLocked()
                    wakeUpPassiveLensLocked(targetLens)
                }
            } else {
                // Crossing to already-active lens - cancel any wake-up and restart idle timer
                cancelWakeUpLocked()
                startIdleTimerLocked()
            }
        } else {
            // Not crossing boundary - manage idle/cooldown timers
            val targetLens = if (targetIsUltra) Lens.ULTRAWIDE else Lens.WIDE
            val passiveLens = getPassiveLensLocked()
            if (targetLens == passiveLens) {
                // Moving towards passive lens but not crossing
                if (!isPassiveLensWakingUp && isPassiveLensInStandby && passiveLensInStandbyType == passiveLens) {
                    cancelCooldownTimerLocked()
                    wakeUpPassiveLensLocked(passiveLens)
                }
            } else {
                // Moving within active lens territory
                cancelCooldownTimerLocked()
                startIdleTimerLocked()
            }
        }
    }

    fun onZoomChanged(zoom: Float, generation: Long = -1L) {
        val gen = if (generation >= 0L) generation else latestAnimationGeneration
        synchronized(zoomAnimLock) {
            if (gen < latestAnimationGeneration) {
                return
            }
            currentZoomForIsp = zoom
        }
        if (isPresetZoomAnimating || isUserDraggingZoom) return
        val handler = backgroundHandler ?: return
        val settledByDelta = abs(zoom - targetZoomHintForIsp) < 0.005f
        val settledByTime = (SystemClock.uptimeMillis() - lastZoomInputUptimeMs) >= ZOOM_SETTLE_DEBOUNCE_MS
        if (settledByDelta && settledByTime) {
            handler.post {
                if (isPresetZoomAnimating || isUserDraggingZoom) return@post
                val stillCurrent = synchronized(zoomAnimLock) {
                    gen >= latestAnimationGeneration && lastSettledGeneration != gen
                }
                if (!stillCurrent) return@post
                hasPendingZoomSettle = false
                claimAndApplySettlement(zoom, gen, "deltaSettle")
            }
        } else if (settledByDelta) {
            handler.post {
                if (isPresetZoomAnimating || isUserDraggingZoom) return@post
                val stillCurrent = synchronized(zoomAnimLock) {
                    gen >= latestAnimationGeneration && lastSettledGeneration != gen
                }
                if (!stillCurrent) return@post
                synchronized(zoomAnimLock) {
                    hasPendingZoomSettle = true
                }
                scheduleZoomSettleTimer(
                    handler,
                    gen,
                    ZOOM_SETTLE_DEBOUNCE_MS,
                    presetFallback = false
                )
            }
        }
    }

    /**
     * Applies standby FPS Boost / AF mode / ISP crop repeating request updates strictly after
     * zoom animations and touch gestures have fully settled. At most once per generation.
     */
    fun onZoomSettled(zoom: Float, generation: Long = -1L) {
        val gen = if (generation >= 0L) generation else latestAnimationGeneration
        // Reject stray/mismatched callbacks before they can touch ISP state. A preset
        // animation for this generation must only settle with its own target zoom.
        synchronized(zoomAnimLock) {
            if (isPresetZoomAnimating && activePresetGeneration != -1L) {
                if (gen != activePresetGeneration) {
                    logZoomAnim(
                        "event=onZoomSettledRejected gen=$gen reason=genMismatch " +
                            "active=${activePresetGeneration} zoom=${fmtZoom(zoom)}"
                    )
                    return
                }
                if (abs(zoom - currentPresetTargetZoom) > PRESET_SETTLE_TARGET_EPSILON) {
                    logZoomAnim(
                        "event=onZoomSettledRejected gen=$gen reason=targetMismatch " +
                            "zoom=${fmtZoom(zoom)} expected=${fmtZoom(currentPresetTargetZoom)}"
                    )
                    return
                }
            }
        }
        val handler = backgroundHandler ?: return
        // Defer settlement (and any ISP bin changes) until the active drag ends.
        if (isUserDraggingZoom) {
            logZoomAnim(
                "event=onZoomSettledDeferred gen=$gen reason=dragging zoom=${fmtZoom(zoom)}"
            )
            synchronized(zoomAnimLock) {
                if (gen >= latestAnimationGeneration) {
                    hasPendingZoomSettle = true
                    scheduleZoomSettleTimer(
                        handler,
                        gen,
                        ZOOM_SETTLE_DEBOUNCE_MS,
                        presetFallback = false
                    )
                }
            }
            return
        }
        val claimed = synchronized(zoomAnimLock) {
            val ok = claimSettlementLocked(gen, zoom, "renderer")
            if (ok) {
                cancelPendingSettleTimerLocked(handler)
            }
            ok
        }
        if (!claimed) return
        logZoomAnim(
            "event=onZoomSettled gen=$gen reason=renderer zoom=${fmtZoom(zoom)}"
        )
        val apply = {
            val stillCurrent = synchronized(zoomAnimLock) {
                gen >= latestAnimationGeneration
            }
            if (stillCurrent) {
                applyZoomIspTransitionsLocked()
            } else {
                logZoomAnim(
                    "event=onZoomSettledIgnored gen=$gen reason=newerGeneration " +
                        "latest=$latestAnimationGeneration"
                )
            }
        }
        if (Looper.myLooper() == handler.looper) {
            apply()
        } else {
            handler.post { apply() }
        }
    }

    /**
     * Ensures Wide ISP crop unlocks to 1.0x (or target bin) immediately when zooming out so GL never
     * hits the wideScale >= 1.0 floor and skips the zoom-out transition, and wakes target lens early.
     */
    private fun prepareImmediateIspForTargetLocked(targetZoom: Float, isPresetAnimation: Boolean) {
        if (!isStarted || isCalibrationModeActive || isActionModeEnabled) return

        var wideChanged = false
        var ultraChanged = false

        // During any preset animation (zoom-in or zoom-out) keep Wide ISP at full-FOV 1.0x
        // so only GL handles the smooth zoom; this ensures a high ISP bin from a settled >3x
        // state is released before the first animation frame instead of freezing mid-flight.
        // Applied ISP bins are deferred until onZoomSettled.
        if (isPresetAnimation) {
            if (appliedWideIspZoom > 1.01f) {
                appliedWideIspZoom = 1.0f
                wideChanged = true
            }
        } else if (isUserDraggingZoom && targetZoom >= 1.0f &&
            targetZoom > currentZoomForIsp + 0.01f && appliedWideIspZoom > 1.01f
        ) {
            appliedWideIspZoom = 1.0f
            wideChanged = true
        } else if (isUserDraggingZoom && targetZoom < currentZoomForIsp - 0.03f &&
            appliedWideIspZoom > 1.01f && targetZoom < appliedWideIspZoom + 0.25f
        ) {
            // When user is actively dragging to zoom out, drop Wide ISP zoom to 1.0f in a single
            // step as soon as target approaches the active ISP crop so GL never hits the 1.0f floor
            // or stalls waiting on stepped HAL re-crops.
            appliedWideIspZoom = 1.0f
            wideChanged = true
        } else {
            val desiredWideDown = computeDesiredWideIspZoom(targetZoom, targetZoom)
            if (targetZoom < appliedWideIspZoom - 0.05f && desiredWideDown < appliedWideIspZoom - 0.01f) {
                appliedWideIspZoom = desiredWideDown
                wideChanged = true
            }
        }

        if (targetZoom < 1.0f && !appliedUltraActiveIsp) {
            appliedUltraActiveIsp = true
            lastNotifiedUltraActiveIsp = true
            ultraChanged = true
        }

        if (isPresetAnimation && targetZoom >= 1.0f && !appliedWideActiveIsp) {
            appliedWideActiveIsp = true
            lastNotifiedWideActiveIsp = true
            wideChanged = true
        }

        if (wideChanged && wideSlot.device != null && wideSlot.session != null && !wideSlot.isClosing) {
            updateRepeatingRequest(wideSlot)
        }
        if (ultraChanged && ultraSlot.device != null && ultraSlot.session != null && !ultraSlot.isClosing) {
            updateRepeatingRequest(ultraSlot)
        }
    }

    private fun isUltraIspWarmNeeded(zoom: Float, targetZoom: Float): Boolean {
        return (zoom < 1.0f) ||
            (targetZoom < 1.0f) ||
            (zoom <= 1.8f && targetZoom < zoom - 0.05f)
    }

    private fun computeDesiredWideIspZoom(zoom: Float, targetZoom: Float): Float {
        if (isCalibrationModeActive || targetZoom < 1.0f || zoom <= 1.0f) {
            return 1.0f
        }
        // Discrete stepped ISP bins keep ~18%-29% GL zoom-out headroom so zoom-out never freezes waiting on HAL
        val eff = min(zoom, targetZoom)
        return when {
            appliedWideIspZoom > 2.4f -> when {
                eff < 1.55f -> 1.0f
                eff < 2.20f -> 1.35f
                eff < 3.25f -> 1.90f
                else -> 2.80f
            }
            appliedWideIspZoom > 1.6f -> when {
                eff < 1.55f -> 1.0f
                eff < 2.20f -> 1.35f
                eff >= 3.70f -> 2.80f
                else -> 1.90f
            }
            appliedWideIspZoom > 1.15f -> when {
                eff < 1.55f -> 1.0f
                eff >= 3.70f -> 2.80f
                eff >= 2.50f -> 1.90f
                else -> 1.35f
            }
            else -> when {
                eff >= 3.70f -> 2.80f
                eff >= 2.50f -> 1.90f
                eff >= 1.70f -> 1.35f
                else -> 1.0f
            }
        }
    }

    private fun computeDesiredUltraIspZoom(): Float {
        // Lock Ultrawide to full-sensor 1.0f in every state so FOV never narrows on setRepeatingRequest()
        return 1.0f
    }

    private fun applyZoomIspTransitionsLocked(deferWideIspRaise: Boolean = false) {
        if (isActionModeEnabled || isActionModeBlockingWide) return
        val newWideActive = (currentZoomForIsp >= 1.0f) || (targetZoomHintForIsp >= 1.0f)
        val newUltraActive = isUltraIspWarmNeeded(currentZoomForIsp, targetZoomHintForIsp)

        val desiredWideZoomUnlocked =
            computeDesiredWideIspZoom(currentZoomForIsp, targetZoomHintForIsp)
        // While a preset animation is active, keep Wide ISP locked at full-FOV 1.0x for the
        // whole flight (never bounce to a higher crop bin mid-animation); the final bin is
        // applied once on settle. During user drag, never raise the crop bin either.
        val deferRaiseNow = deferWideIspRaise || synchronized(zoomAnimLock) {
            pendingWideIspRaiseRunnable != null
        }
        val desiredWideZoom = if (isPresetZoomAnimating) {
            1.0f
        } else if (isUserDraggingZoom) {
            if (desiredWideZoomUnlocked > appliedWideIspZoom + 0.01f) {
                1.0f
            } else {
                min(desiredWideZoomUnlocked, appliedWideIspZoom)
            }
        } else if (deferRaiseNow) {
            // Settlement applies lens transitions immediately but never raises Wide ISP
            // above its current value until the idle grace timer expires.
            min(desiredWideZoomUnlocked, appliedWideIspZoom.coerceAtLeast(1.0f))
        } else {
            desiredWideZoomUnlocked
        }
        val desiredUltraZoom = computeDesiredUltraIspZoom()

        val wideZoomChanged = abs(desiredWideZoom - appliedWideIspZoom) > 0.01f
        val ultraZoomChanged = abs(desiredUltraZoom - appliedUltraIspZoom) > 0.01f

        lastNotifiedWideActiveIsp = newWideActive
        lastNotifiedUltraActiveIsp = newUltraActive

        if (!isStarted) {
            appliedWideActiveIsp = newWideActive
            appliedUltraActiveIsp = newUltraActive
            appliedWideIspZoom = desiredWideZoom
            appliedUltraIspZoom = desiredUltraZoom
            return
        }

        val wideChanged = (newWideActive != appliedWideActiveIsp) || wideZoomChanged
        val ultraChanged = (newUltraActive != appliedUltraActiveIsp) || ultraZoomChanged

        appliedWideActiveIsp = newWideActive
        appliedUltraActiveIsp = newUltraActive
        if (wideZoomChanged) appliedWideIspZoom = desiredWideZoom
        if (ultraZoomChanged) appliedUltraIspZoom = desiredUltraZoom

        if (wideChanged && wideSlot.device != null && wideSlot.session != null && !wideSlot.isClosing) {
            updateRepeatingRequest(wideSlot)
        }
        if (ultraChanged && ultraSlot.device != null && ultraSlot.session != null && !ultraSlot.isClosing) {
            updateRepeatingRequest(ultraSlot)
        }
    }

    // ========== Automatic Adaptive Lens Load Manager ==========

    private fun cancelAllPowerTimersLocked() {
        idleTimerRunnable?.let { backgroundHandler?.removeCallbacks(it) }
        wakeUpTimerRunnable?.let { backgroundHandler?.removeCallbacks(it) }
        cooldownTimerRunnable?.let { backgroundHandler?.removeCallbacks(it) }
        idleTimerRunnable = null
        wakeUpTimerRunnable = null
        cooldownTimerRunnable = null
    }

    private fun ensureBothLensesOpenAndStreamingLocked() {
        if (wideSlot.device == null && !wideSlot.isOpening) openSlot(wideSlot)
        if (ultrawideCameraId != null && ultraSlot.device == null && !ultraSlot.isOpening) {
            openSlot(ultraSlot)
        }
        // If already open but not streaming, ensure sessions are created
        if (wideSlot.device != null && wideSlot.session == null && !wideSlot.isClosing) {
            createPreviewSession(wideSlot)
        }
        if (ultraSlot.device != null && ultraSlot.session == null && !ultraSlot.isClosing) {
            createPreviewSession(ultraSlot)
        }
    }

    private fun startIdleTimerLocked() {
        cancelAllPowerTimersLocked()
        // Power saving OFF or user is actively dragging zoom: never schedule passive-lens standby.
        if (!powerSaveModeEnabled || isUserDraggingZoom || isActionModeEnabled) return
        idleTimerRunnable = Runnable {
            if (isStarted && powerSaveModeEnabled && !isUserDraggingZoom && !isActionModeEnabled) {
                putPassiveLensToStandbyLocked()
            }
        }
        backgroundHandler?.postDelayed(idleTimerRunnable!!, IDLE_TIMER_MS)
    }

    private fun putPassiveLensToStandbyLocked() {
        if (!powerSaveModeEnabled || isUserDraggingZoom || isActionModeEnabled) return
        val passiveLens = getPassiveLensLocked()
        passiveLensInStandbyType = passiveLens
        val passiveSlot = slotFor(passiveLens)

        if (passiveSlot.device != null && !passiveSlot.isClosing) {
            isPassiveLensInStandby = true
            // Reconfigure to minimum resolution, lowest FPS, disable ISP features
            reconfigureSlotToLowLoadLocked(passiveSlot)
        }
    }

    private fun reconfigureSlotToLowLoadLocked(slot: CameraSlot) {
        // Close current session and create new one with minimal settings
        // Stop repeating request to save power immediately
        slot.session?.let { session ->
            try {
                session.stopRepeating()
            } catch (_: Exception) {}
        }
        slot.isStreaming = false
        // The session will be recreated with low-load settings when needed
        closeSessionSafely(slot, abortFirst = true)
    }

    private fun restorePassiveLensFromStandbyLocked(passiveLens: Lens): Boolean {
        val passiveSlot = slotFor(passiveLens)
        if (passiveSlot.device != null && !passiveSlot.isClosing) {
            // Restore to full resolution, normal FPS, normal ISP settings
            createPreviewSession(passiveSlot)
            return true
        } else if (!passiveSlot.isBusyOrOpen()) {
            openSlot(passiveSlot)
            return true
        }
        return false
    }

    private fun wakeUpPassiveLensLocked(targetLens: Lens) {
        if (isPassiveLensWakingUp) return
        isPassiveLensWakingUp = true

        val success = restorePassiveLensFromStandbyLocked(targetLens)
        if (success) {
            wakeUpTimerRunnable = Runnable {
                isPassiveLensWakingUp = false
                if (isStarted) {
                    // Wake-up complete - passive lens is now ready at full resolution
                    isPassiveLensInStandby = false
                    passiveLensInStandbyType = null
                    // Start cooldown timer after successful wake-up
                    startCooldownTimerLocked()
                }
            }
            backgroundHandler?.postDelayed(wakeUpTimerRunnable!!, WAKE_UP_TIMER_MS)
        } else {
            isPassiveLensWakingUp = false
        }
    }

    private fun cancelWakeUpLocked() {
        wakeUpTimerRunnable?.let { backgroundHandler?.removeCallbacks(it) }
        wakeUpTimerRunnable = null
        isPassiveLensWakingUp = false
    }

    private fun startCooldownTimerLocked() {
        cooldownTimerRunnable?.let { backgroundHandler?.removeCallbacks(it) }
        cooldownTimerRunnable = Runnable {
            if (isStarted && powerSaveModeEnabled) {
                putPassiveLensToStandbyLocked()
            }
        }
        backgroundHandler?.postDelayed(cooldownTimerRunnable!!, COOLDOWN_TIMER_MS)
    }

    private fun cancelCooldownTimerLocked() {
        cooldownTimerRunnable?.let { backgroundHandler?.removeCallbacks(it) }
        cooldownTimerRunnable = null
    }

    private fun getPassiveLensLocked(): Lens {
        // In Action Mode, Wide is always passive (disabled)
        if (isActionModeEnabled || isActionModeBlockingWide) return Lens.WIDE
        // Determine which lens is passive based on current/target zoom
        val isUltraActive = (currentZoomForIsp < 1.0f) || (targetZoomHintForIsp < 1.0f)
        return if (isUltraActive) Lens.WIDE else Lens.ULTRAWIDE
    }

    private fun getActiveLensLocked(): Lens {
        // In Action Mode, Ultrawide is always active
        if (isActionModeEnabled || isActionModeBlockingWide) return Lens.ULTRAWIDE
        val isUltraActive = (currentZoomForIsp < 1.0f) || (targetZoomHintForIsp < 1.0f)
        return if (isUltraActive) Lens.ULTRAWIDE else Lens.WIDE
    }

    fun reconfigureVideoStream(streamSize: Size, fps: Int) {
        preferredStreamSize = streamSize
        targetFps = fps
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted || isPhotoModeActive) return@post
            currentStreamSize = preferredStreamSize
            triedDual720pFallback = (preferredStreamSize == SIZE_720P)
            reopenActiveSessionsLocked()
        }
    }

    private fun reopenActiveSessionsLocked() {
        cancelPendingStillCaptureLocked(notifyNull = true)
        wideSlot.stillJpegArmed = false
        ultraSlot.stillJpegArmed = false
        closeImageReader(wideSlot)
        closeImageReader(ultraSlot)
        listener.onStreamSizeChanged(currentStreamSize)

        if (isActionModeEnabled || isActionModeBlockingWide) {
            if (wideSlot.device != null && !wideSlot.isClosing) {
                closeSlotFast(wideSlot)
            }
            if (ultraSlot.device != null && !ultraSlot.isClosing) {
                closeSessionSafely(ultraSlot, abortFirst = true)
                createPreviewSession(ultraSlot)
            } else if (!ultraSlot.isBusyOrOpen()) {
                openSlot(ultraSlot)
            }
            return
        }

        if (operatingMode == OperatingMode.FAST_HOT_SWAP) {
            listener.onOperatingModeChanged(operatingMode, currentStreamSize)
            val activeSlot = slotFor(hotSwapActiveLens)
            if (activeSlot.device != null && !activeSlot.isClosing) {
                closeSessionSafely(activeSlot, abortFirst = true)
                createPreviewSession(activeSlot)
            } else if (!activeSlot.isBusyOrOpen()) {
                openSlot(activeSlot)
            }
            return
        }

        if (wideSlot.device != null && !wideSlot.isClosing &&
            ultraSlot.device != null && !ultraSlot.isClosing
        ) {
            // Reconfigure sequentially (Wide first, then Ultrawide in onSlotStreamingStarted) to avoid CamX session race
            operatingMode = OperatingMode.DETECTING
            listener.onOperatingModeChanged(operatingMode, currentStreamSize)
            closeSessionSafely(ultraSlot, abortFirst = true)
            closeSessionSafely(wideSlot, abortFirst = true)
            createPreviewSession(wideSlot)
        } else {
            pendingStartAfterClose = true
            if (wideSlot.device != null && !wideSlot.isClosing) {
                closeSlotFast(wideSlot)
            }
            if (ultraSlot.device != null && !ultraSlot.isClosing) {
                closeSlotFast(ultraSlot)
            }
        }
    }

    fun switchLens(targetLens: Lens) {
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted) return@post

            // Automatic adaptive load manager: handle passive lens in standby
            val passiveLens = getPassiveLensLocked()
            if (targetLens == passiveLens) {
                // Need to wake up passive lens from standby
                if (isPassiveLensWakingUp) return@post // Already waking up
                cancelCooldownTimerLocked()
                wakeUpPassiveLensLocked(targetLens)
                return@post
            } else {
                // Switching to already-active lens
                cancelCooldownTimerLocked()
                startIdleTimerLocked()
                if (operatingMode == OperatingMode.DUAL_ISP_INSTANT) {
                    hotSwapActiveLens = targetLens
                } else {
                    performHotSwapLocked(targetLens)
                }
                return@post
            }
        }
    }

    private fun performHotSwapLocked(targetLens: Lens) {
        val targetId = cameraIdFor(targetLens)
        if (targetId == null) {
            Log.w(TAG, "Cannot switch to $targetLens: camera ID unavailable")
            return
        }

        val targetSlot = slotFor(targetLens)
        val otherSlot = slotFor(if (targetLens == Lens.WIDE) Lens.ULTRAWIDE else Lens.WIDE)

        if (targetSlot.device != null && !targetSlot.isClosing && !otherSlot.isBusyOrOpen()) {
            hotSwapActiveLens = targetLens
            hotSwapPendingLens = null
            return
        }

        if (targetSlot.isOpening && !targetSlot.isClosing && !otherSlot.isBusyOrOpen()) {
            hotSwapActiveLens = targetLens
            hotSwapPendingLens = null
            return
        }

        hotSwapPendingLens = targetLens
        hotSwapRetryCount = 0

        if (otherSlot.isClosing || targetSlot.isClosing) {
            return
        }

        if (otherSlot.device != null) {
            closeSlotFast(otherSlot)
        } else if (!otherSlot.isOpening && !targetSlot.isBusyOrOpen()) {
            val next = hotSwapPendingLens ?: return
            hotSwapPendingLens = null
            hotSwapActiveLens = next
            openSlot(slotFor(next))
        }
    }

    fun setTorchEnabled(enabled: Boolean) {
        isTorchEnabled = enabled
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted) return@post
            if (wideSlot.device != null && wideSlot.session != null && !wideSlot.isClosing) {
                updateRepeatingRequest(wideSlot)
            }
        }
    }

    fun setExposureCompensationEv(evStops: Float) {
        targetEvStops = evStops.coerceIn(-2.0f, 2.0f)
        refreshBothSlots()
    }

    fun setPhotoModeActive(active: Boolean) {
        if (isPhotoModeActive == active) return
        isPhotoModeActive = active
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted) return@post
            if (active) {
                currentStreamSize = SIZE_PHOTO_4_3
                triedDual720pFallback = false
            } else {
                closeImageReader(wideSlot)
                closeImageReader(ultraSlot)
                currentStreamSize = preferredStreamSize
                triedDual720pFallback = (preferredStreamSize == SIZE_720P)
            }
            reopenActiveSessionsLocked()
        }
    }

    /** Lock FPS to 30..30 during video recording to keep shutter speed fast for EIS. */
    fun setRecordingActive(active: Boolean) {
        if (isRecordingActive == active) return
        isRecordingActive = active
        if (!active) {
            wideSlot.eisCapIso = 0
            ultraSlot.eisCapIso = 0
        }
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted) return@post
            // Refresh both slots to apply new FPS range
            if (wideSlot.device != null && wideSlot.session != null && !wideSlot.isClosing) {
                updateRepeatingRequest(wideSlot)
            }
            if (ultraSlot.device != null && ultraSlot.session != null && !ultraSlot.isClosing) {
                updateRepeatingRequest(ultraSlot)
            }
        }
    }

    /** Check if passive lens is currently in Low-Load Standby. */
    fun isPassiveLensInStandby(): Boolean = isPassiveLensInStandby

    /** Check if a lens wake-up preparation is in progress. */
    fun isPassiveLensWakingUp(): Boolean = isPassiveLensWakingUp

    /** Get the lens type currently in standby. */
    fun getPassiveLensInStandbyType(): Lens? = passiveLensInStandbyType

    fun captureStillPhoto(
        lens: Lens,
        callback: (jpegBytes: ByteArray?, sensorOrientation: Int, appliedIspZoom: Float) -> Unit
    ) {
        val handler = backgroundHandler
        if (handler == null) {
            callback(null, 90, 1.0f)
            return
        }
        handler.post {
            val activeSlot = slotFor(lens)
            val otherSlot = slotFor(if (lens == Lens.WIDE) Lens.ULTRAWIDE else Lens.WIDE)

            if (!isStarted ||
                pendingStillCapture != null ||
                activeSlot.device == null ||
                activeSlot.isClosing ||
                activeSlot.surface?.isValid != true
            ) {
                callback(null, activeSlot.sensorOrientation, 1.0f)
                return@post
            }

            lateinit var captureState: StillCaptureState
            val timeoutRunnable = Runnable {
                val active = slotFor(lens)
                Log.w(TAG, "Still JPEG capture timed out for $lens; restoring preview & GL fallback")
                finishStillCaptureLocked(captureState, null, active.sensorOrientation, restoreDual = true)
            }
            captureState = StillCaptureState(lens, callback, timeoutRunnable)
            pendingStillCapture = captureState
            handler.postDelayed(timeoutRunnable, STILL_CAPTURE_TIMEOUT_MS)

            // Release standby slot first so Spectra 350 runs single ZSLSnapshotJpeg cleanly without crashing CamX
            if (otherSlot.device != null && !otherSlot.isClosing) {
                captureState.phase = StillCapturePhase.WAITING_OTHER_CLOSE
                closeSlotFast(otherSlot)
            } else if (otherSlot.isClosing) {
                captureState.phase = StillCapturePhase.WAITING_OTHER_CLOSE
            } else {
                proceedWithArmedStillSessionLocked(captureState)
            }
        }
    }

    private fun proceedWithArmedStillSessionLocked(state: StillCaptureState) {
        val activeSlot = slotFor(state.targetLens)
        if (!isStarted || activeSlot.device == null || activeSlot.isClosing || activeSlot.surface?.isValid != true) {
            finishStillCaptureLocked(state, null, activeSlot.sensorOrientation, restoreDual = false)
            return
        }

        val reader = ensureJpegImageReader(activeSlot)
        if (reader == null) {
            finishStillCaptureLocked(state, null, activeSlot.sensorOrientation, restoreDual = true)
            return
        }

        activeSlot.stillJpegArmed = true
        state.phase = StillCapturePhase.WAITING_STILL_SESSION
        state.settledFrames = 0
        closeSessionSafely(activeSlot, abortFirst = true)
        createPreviewSession(activeSlot)
    }

    private fun triggerArmedStillRequestLocked(slot: CameraSlot, state: StillCaptureState) {
        val handler = backgroundHandler ?: return
        val session = slot.session
        val reader = slot.jpegImageReader
        if (session == null || reader == null || !reader.surface.isValid) {
            finishStillCaptureLocked(state, null, slot.sensorOrientation, restoreDual = true)
            return
        }

        state.phase = StillCapturePhase.WAITING_JPEG_BUFFER
        reader.setOnImageAvailableListener({ r ->
            val image = try {
                r.acquireLatestImage()
            } catch (_: Exception) {
                null
            } ?: return@setOnImageAvailableListener

            val bytes = try {
                val buf = image.planes[0].buffer
                ByteArray(buf.remaining()).also { buf.get(it) }
            } catch (e: Exception) {
                Log.w(TAG, "Failed reading JPEG buffer from ImageReader", e)
                null
            } finally {
                image.close()
            }

            finishStillCaptureLocked(state, bytes, slot.sensorOrientation, restoreDual = true)
        }, handler)

        val stillReq = buildStillCaptureRequest(slot, reader.surface)
        if (stillReq == null) {
            finishStillCaptureLocked(state, null, slot.sensorOrientation, restoreDual = true)
            return
        }
        state.appliedIspZoom = (stillReq.tag as? Float) ?: 1.0f

        try {
            session.capture(
                stillReq,
                object : CameraCaptureSession.CaptureCallback() {
                    override fun onCaptureFailed(
                        s: CameraCaptureSession,
                        request: CaptureRequest,
                        failure: CaptureFailure
                    ) {
                        Log.w(TAG, "Still capture failed (${failure.reason}) on ${slot.lens}")
                        finishStillCaptureLocked(state, null, slot.sensorOrientation, restoreDual = true)
                    }
                },
                handler
            )
        } catch (e: Exception) {
            Log.w(TAG, "Exception triggering still capture on ${slot.lens}", e)
            finishStillCaptureLocked(state, null, slot.sensorOrientation, restoreDual = true)
        }
    }

    private fun finishStillCaptureLocked(
        state: StillCaptureState,
        bytes: ByteArray?,
        sensorOrientation: Int,
        restoreDual: Boolean
    ) {
        if (!state.completed.compareAndSet(false, true)) return
        backgroundHandler?.removeCallbacks(state.timeoutRunnable)
        if (pendingStillCapture === state) {
            pendingStillCapture = null
        }

        val activeSlot = slotFor(state.targetLens)
        activeSlot.jpegImageReader?.setOnImageAvailableListener(null, null)
        activeSlot.stillJpegArmed = false
        closeImageReader(activeSlot)

        state.callback(bytes, sensorOrientation, state.appliedIspZoom)

        if (restoreDual && isStarted && activeSlot.device != null && !activeSlot.isClosing) {
            closeSessionSafely(activeSlot, abortFirst = true)
            operatingMode = if (ultrawideCameraId != null) {
                OperatingMode.DETECTING
            } else {
                OperatingMode.FAST_HOT_SWAP
            }
            hotSwapActiveLens = activeSlot.lens
            createPreviewSession(activeSlot)
        }
    }

    private fun cancelPendingStillCaptureLocked(notifyNull: Boolean) {
        val state = pendingStillCapture ?: return
        if (state.completed.compareAndSet(false, true)) {
            backgroundHandler?.removeCallbacks(state.timeoutRunnable)
            pendingStillCapture = null
            val activeSlot = slotFor(state.targetLens)
            activeSlot.stillJpegArmed = false
            closeImageReader(activeSlot)
            if (notifyNull) {
                state.callback(null, activeSlot.sensorOrientation, state.appliedIspZoom)
            }
        }
    }

    fun setManualFocusDistance(diopters: Float?) {
        manualFocusDistance = diopters?.coerceAtLeast(0f)
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted) return@post
            if (wideSlot.device != null && wideSlot.session != null && !wideSlot.isClosing) {
                updateRepeatingRequest(wideSlot)
            }
        }
    }

    fun setManualExposureTimeNs(exposureNs: Long?) {
        manualExposureTimeNs = exposureNs?.coerceAtLeast(1_000L)
        refreshBothSlots()
    }

    fun setManualIso(iso: Int?) {
        manualIso = iso?.coerceAtLeast(25)
        refreshBothSlots()
    }

    fun setManualWhiteBalanceKelvin(kelvin: Int?) {
        manualWbKelvin = kelvin?.coerceIn(2300, 7500)
        refreshBothSlots()
    }

    private fun refreshBothSlots() {
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted) return@post
            if (wideSlot.device != null && wideSlot.session != null && !wideSlot.isClosing) {
                updateRepeatingRequest(wideSlot)
            }
            if (ultraSlot.device != null && ultraSlot.session != null && !ultraSlot.isClosing) {
                updateRepeatingRequest(ultraSlot)
            }
        }
    }

    fun triggerTapToFocusAndMetering(
        normX: Float,
        normY: Float,
        currentZoom: Float,
        ultraToWideScaleRatio: Float
    ) {
        val handler = backgroundHandler ?: return
        handler.post {
            if (!isStarted) return@post
            val isUltra = currentZoom < 1.0f
            val targetSlot = if (isUltra && ultraSlot.session != null && !ultraSlot.isClosing) {
                ultraSlot
            } else {
                wideSlot
            }

            val session = targetSlot.session ?: return@post
            val chars = targetSlot.characteristics ?: return@post
            if (targetSlot.device == null || targetSlot.isClosing) return@post

            val effectiveScale = if (isUltra) {
                val t = ((currentZoom - 0.6f) / 0.4f).coerceIn(0f, 1f)
                1.0f + (ultraToWideScaleRatio.coerceAtLeast(1.0f) - 1.0f) * t
            } else {
                currentZoom.coerceAtLeast(1.0f)
            }

            val rect = computeMeteringRectangle(
                normX = normX,
                normY = normY,
                effectiveScale = effectiveScale,
                sensorOrientation = targetSlot.sensorOrientation,
                characteristics = chars
            ) ?: return@post

            val maxAeRegions = chars.get(CameraCharacteristics.CONTROL_MAX_REGIONS_AE) ?: 0
            val maxAfRegions = chars.get(CameraCharacteristics.CONTROL_MAX_REGIONS_AF) ?: 0
            val isManualAe = isPhotoModeActive && (manualExposureTimeNs != null || manualIso != null)
            val isManualFocus = isPhotoModeActive && manualFocusDistance != null
            if (maxAeRegions > 0 && !isManualAe) {
                targetSlot.aeRegions = arrayOf(rect)
            }

            if (targetSlot.lens == Lens.WIDE && maxAfRegions > 0 && !isManualFocus) {
                targetSlot.afRegions = arrayOf(rect)
            }

            // Update persistent repeating request with new AE/AF metering regions
            updateRepeatingRequest(targetSlot)

            // Trigger active AF scan ONLY on Wide (ID "0") when AF is active; skip manual focus & fixed-focus Ultrawide
            if (targetSlot.lens == Lens.WIDE && !isManualFocus) {
                val callback = targetSlot.captureCallback
                try {
                    buildPreviewRequest(
                        targetSlot,
                        afTriggerMode = CaptureRequest.CONTROL_AF_TRIGGER_CANCEL
                    )?.let { cancelReq ->
                        session.capture(cancelReq, callback, backgroundHandler)
                    }
                    buildPreviewRequest(
                        targetSlot,
                        afTriggerMode = CaptureRequest.CONTROL_AF_TRIGGER_START
                    )?.let { startReq ->
                        session.capture(startReq, callback, backgroundHandler)
                    }
                } catch (e: CameraAccessException) {
                    Log.w(TAG, "Tap-to-focus capture failed", e)
                } catch (e: IllegalStateException) {
                    Log.w(TAG, "Session closed during tap-to-focus", e)
                }
            }
        }
    }

    fun stop() {
        val handler = backgroundHandler
        if (handler == null) {
            isStarted = false
            return
        }

        if (Looper.myLooper() == handler.looper) {
            stopOnHandler()
            return
        }

        val latch = CountDownLatch(1)
        handler.post {
            stopLatch = latch
            stopOnHandler()
            checkStopLatchComplete()
        }

        try {
            if (!latch.await(STOP_WAIT_TIMEOUT_MS, TimeUnit.MILLISECONDS)) {
                Log.w(TAG, "Timed out waiting for dual camera close in stop()")
            }
        } catch (_: InterruptedException) {
            Thread.currentThread().interrupt()
        }

        stopBackgroundThread()
    }

    private fun stopOnHandler() {
        isStarted = false
        cancelPendingStillCaptureLocked(notifyNull = true)
        hotSwapPendingLens = null
        wideSlot.surface = null
        ultraSlot.surface = null
        wideSlot.stillJpegArmed = false
        ultraSlot.stillJpegArmed = false

        if (wideSlot.device != null && !wideSlot.isClosing) {
            closeSlotFast(wideSlot)
        } else {
            closeSessionSafely(wideSlot, abortFirst = true)
        }
        closeImageReader(wideSlot)

        if (ultraSlot.device != null && !ultraSlot.isClosing) {
            closeSlotFast(ultraSlot)
        } else {
            closeSessionSafely(ultraSlot, abortFirst = true)
        }
        closeImageReader(ultraSlot)
    }

    private fun closeImageReader(slot: CameraSlot) {
        try {
            slot.jpegImageReader?.setOnImageAvailableListener(null, null)
            slot.jpegImageReader?.close()
        } catch (_: Exception) {
        }
        slot.jpegImageReader = null
        slot.jpegSize = null
    }

    private fun ensureJpegImageReader(slot: CameraSlot): ImageReader? {
        val chars = slot.characteristics ?: return null
        val map = chars.get(CameraCharacteristics.SCALER_STREAM_CONFIGURATION_MAP) ?: return null
        val jpegSizes = map.getOutputSizes(ImageFormat.JPEG) ?: return null
        if (jpegSizes.isEmpty()) return null

        val preferredTarget = if (slot.lens == Lens.WIDE) WIDE_JPEG_TARGET else ULTRA_JPEG_TARGET
        val chosen = jpegSizes.firstOrNull {
            it.width == preferredTarget.width && it.height == preferredTarget.height
        } ?: jpegSizes.filter {
            it.height > 0 && kotlin.math.abs((it.width.toFloat() / it.height.toFloat()) - (4f / 3f)) <= 0.03f &&
                it.width <= preferredTarget.width
        }.maxByOrNull { it.width * it.height }
            ?: jpegSizes.maxByOrNull { it.width * it.height }
            ?: return null

        val existing = slot.jpegImageReader
        if (existing != null && slot.jpegSize == chosen) {
            return existing
        }
        closeImageReader(slot)
        return ImageReader.newInstance(chosen.width, chosen.height, ImageFormat.JPEG, 2).also {
            slot.jpegImageReader = it
            slot.jpegSize = chosen
            Log.i(TAG, "Armed full-res JPEG ImageReader for ${slot.lens}: ${chosen.width}x${chosen.height}")
        }
    }

    private fun checkStopLatchComplete() {
        val latch = stopLatch ?: return
        if (!isStarted &&
            !wideSlot.isClosing && wideSlot.device == null && !wideSlot.isOpening &&
            !ultraSlot.isClosing && ultraSlot.device == null && !ultraSlot.isOpening
        ) {
            stopLatch = null
            latch.countDown()
        }
    }

    private fun openSlot(slot: CameraSlot, retryCount: Int = 0) {
        if (slot.lens == Lens.WIDE && (isActionModeEnabled || isActionModeBlockingWide)) return
        val cameraId = slot.cameraId ?: return
        val surface = slot.surface
        if (!isStarted || surface == null || !surface.isValid) return

        if (ContextCompat.checkSelfPermission(context, Manifest.permission.CAMERA)
            != PackageManager.PERMISSION_GRANTED
        ) {
            listener.onCameraError("Izin kamera belum diberikan.")
            return
        }

        try {
            val characteristics = cameraManager.getCameraCharacteristics(cameraId)
            slot.characteristics = characteristics
            slot.sensorOrientation =
                characteristics.get(CameraCharacteristics.SENSOR_ORIENTATION) ?: 90
            val minFocusDist =
                characteristics.get(CameraCharacteristics.LENS_INFO_MINIMUM_FOCUS_DISTANCE) ?: 0f
            val expRange =
                characteristics.get(CameraCharacteristics.SENSOR_INFO_EXPOSURE_TIME_RANGE)
            val isoRange =
                characteristics.get(CameraCharacteristics.SENSOR_INFO_SENSITIVITY_RANGE)
            listener.onLensCapabilitiesReady(slot.lens, minFocusDist, expRange, isoRange)
            slot.isOpening = true
            slot.isStreaming = false

            cameraManager.openCamera(
                cameraId,
                object : CameraDevice.StateCallback() {
                    override fun onOpened(camera: CameraDevice) {
                        slot.isOpening = false

                        val currentSurface = slot.surface
                        val shouldCloseImmediately = !isStarted ||
                            currentSurface == null ||
                            !currentSurface.isValid ||
                            (slot.lens == Lens.WIDE && (isActionModeEnabled || isActionModeBlockingWide)) ||
                            (operatingMode == OperatingMode.FAST_HOT_SWAP &&
                                hotSwapPendingLens != null &&
                                hotSwapPendingLens != slot.lens)

                        if (shouldCloseImmediately) {
                            slot.device = camera
                            closeSlotFast(slot)
                            return
                        }

                        slot.device = camera
                        createPreviewSession(slot)
                    }

                    override fun onClosed(camera: CameraDevice) {
                        if (slot.device === camera) {
                            slot.device = null
                        }
                        slot.isOpening = false
                        slot.isClosing = false
                        slot.isStreaming = false

                        if (!isStarted) {
                            checkStopLatchComplete()
                            return
                        }

                        if (pendingStartAfterClose && !wideSlot.isClosing && !ultraSlot.isClosing) {
                            pendingStartAfterClose = false
                            val sWide = wideSlot.surface
                            val sUltra = ultraSlot.surface
                            if (sWide != null && sUltra != null && sWide.isValid && sUltra.isValid) {
                                start(
                                    sWide,
                                    sUltra,
                                    hotSwapActiveLens,
                                    currentZoomForIsp,
                                    preferredStreamSize,
                                    targetFps
                                )
                            }
                            return
                        }

                        val stillState = pendingStillCapture
                        if (stillState != null &&
                            stillState.phase == StillCapturePhase.WAITING_OTHER_CLOSE &&
                            slot.lens != stillState.targetLens
                        ) {
                            proceedWithArmedStillSessionLocked(stillState)
                            return
                        }

                        if (operatingMode == OperatingMode.FAST_HOT_SWAP) {
                            val nextLens = hotSwapPendingLens
                            if (nextLens != null) {
                                val nextSlot = slotFor(nextLens)
                                val otherSlot = slotFor(
                                    if (nextLens == Lens.WIDE) Lens.ULTRAWIDE else Lens.WIDE
                                )
                                if (!otherSlot.isBusyOrOpen() && !nextSlot.isBusyOrOpen()) {
                                    hotSwapPendingLens = null
                                    hotSwapActiveLens = nextLens
                                    val attempt = hotSwapRetryCount
                                    hotSwapRetryCount = 0
                                    if (attempt > 0) {
                                        backgroundHandler?.postDelayed(
                                            { openSlot(nextSlot, attempt) },
                                            RETRY_DELAY_MS
                                        )
                                    } else {
                                        openSlot(nextSlot)
                                    }
                                }
                            }
                        }
                    }

                    override fun onDisconnected(camera: CameraDevice) {
                        slot.isOpening = false
                        slot.device = camera
                        closeSlotFast(slot)
                    }

                    override fun onError(camera: CameraDevice, error: Int) {
                        Log.e(TAG, "onError($error) for ${slot.lens} (ID $cameraId) in mode $operatingMode")
                        slot.isOpening = false
                        slot.device = camera

                        // In DETECTING mode, if opening the 2nd camera fails due to
                        // MAX_CAMERAS_IN_USE / CAMERA_IN_USE, immediately fall back to Fast Hot-Swap!
                        if (operatingMode == OperatingMode.DETECTING &&
                            (slot.lens == Lens.ULTRAWIDE || slot.lens == Lens.WIDE) &&
                            (error == ERROR_MAX_CAMERAS_IN_USE || error == ERROR_CAMERA_IN_USE)
                        ) {
                            closeSlotFast(slot)
                            switchToFastHotSwapMode(
                                targetLens = hotSwapActiveLens,
                                reason = "Dual openCamera error=$error"
                            )
                            return
                        }

                        if (pendingStillCapture?.targetLens == slot.lens) {
                            val active = pendingStillCapture
                            if (active != null) {
                                finishStillCaptureLocked(active, null, slot.sensorOrientation, restoreDual = false)
                            }
                        }

                        if (operatingMode == OperatingMode.FAST_HOT_SWAP &&
                            isStarted &&
                            (error == ERROR_CAMERA_IN_USE || error == ERROR_MAX_CAMERAS_IN_USE) &&
                            retryCount < MAX_IN_USE_RETRIES
                        ) {
                            hotSwapPendingLens = slot.lens
                            hotSwapRetryCount = retryCount + 1
                            closeSlotFast(slot)
                            return
                        }

                        closeSlotFast(slot)
                        if (isStarted) {
                            listener.onCameraError("Camera ID $cameraId error ($error)")
                        }
                    }
                },
                backgroundHandler
            )
        } catch (e: CameraAccessException) {
            slot.isOpening = false
            Log.e(TAG, "CameraAccessException opening $cameraId", e)
            if (operatingMode == OperatingMode.DETECTING && slot.lens == Lens.ULTRAWIDE) {
                switchToFastHotSwapMode(
                    targetLens = hotSwapActiveLens,
                    reason = "Dual CameraAccessException: ${e.reason}"
                )
            } else {
                listener.onCameraError("Gagal akses kamera ID $cameraId: ${e.message}")
            }
        } catch (e: SecurityException) {
            slot.isOpening = false
            listener.onCameraError("Izin kamera ditolak.")
        } catch (e: IllegalArgumentException) {
            slot.isOpening = false
            if (operatingMode == OperatingMode.DETECTING && slot.lens == Lens.ULTRAWIDE) {
                switchToFastHotSwapMode(
                    targetLens = Lens.WIDE,
                    reason = "Ultrawide ID $cameraId invalid"
                )
            } else {
                listener.onCameraError("ID kamera $cameraId tidak valid.")
            }
        }
    }

    private fun createPreviewSession(slot: CameraSlot) {
        if (slot.lens == Lens.WIDE && (isActionModeEnabled || isActionModeBlockingWide)) return
        val camera = slot.device ?: return
        val surface = slot.surface ?: return
        val cameraId = slot.cameraId ?: return
        if (slot.characteristics == null || !surface.isValid || !isStarted || slot.isClosing) return

        closeSessionSafely(slot, abortFirst = false)
        slot.streamingSignaled = false

        val captureCallback = object : CameraCaptureSession.CaptureCallback() {
            override fun onCaptureStarted(
                session: CameraCaptureSession,
                request: CaptureRequest,
                timestamp: Long,
                frameNumber: Long
            ) {
                if (slot.session === session) {
                    val taggedZoom = (request.tag as? Float) ?: 1.0f
                    // Speculative request.tag (what we asked for), not what HAL actually applied.
                    listener.onCameraFrameIspZoom(slot.lens, timestamp, taggedZoom, false)
                }
                if (!slot.streamingSignaled && slot.session === session) {
                    slot.streamingSignaled = true
                    slot.isStreaming = true
                    onSlotStreamingStarted(slot)
                }
            }

            override fun onCaptureCompleted(
                session: CameraCaptureSession,
                request: CaptureRequest,
                result: TotalCaptureResult
            ) {
                if (slot.session === session) {
                    // Always track AE exposure/ISO for the EIS exposure cap.
                    val aeExp = result.get(CaptureResult.SENSOR_EXPOSURE_TIME)
                    val aeIso = result.get(CaptureResult.SENSOR_SENSITIVITY)
                    if (aeExp != null && aeExp > 0L) slot.lastAeExposureNs = aeExp
                    if (aeIso != null && aeIso > 0) slot.lastAeIso = aeIso

                    // Track last metered EV for Shutter/ISO priority modes.
                    // Only update when AE is in auto mode (not manual).
                    val aeMode = request.get(CaptureRequest.CONTROL_AE_MODE)
                    if (aeMode == CaptureRequest.CONTROL_AE_MODE_ON &&
                        aeExp != null && aeExp > 0L &&
                        aeIso != null && aeIso > 0
                    ) {
                        lastMeteredEv = aeExp * aeIso.toLong()
                    }
                }
                if (slot.session === session && Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                    val confirmedZoom = result.get(CaptureResult.CONTROL_ZOOM_RATIO)
                    val frameTs = result.get(CaptureResult.SENSOR_TIMESTAMP)
                    if (confirmedZoom != null && confirmedZoom.isFinite() && confirmedZoom >= 1.0f && frameTs != null) {
                        // Confirmed CaptureResult.CONTROL_ZOOM_RATIO for this frame timestamp.
                        listener.onCameraFrameIspZoom(slot.lens, frameTs, confirmedZoom, true)
                    }
                }
                if (slot.lens == Lens.WIDE && slot.session === session) {
                    // Raw diopter setiap frame (Foto, Video, maupun Kalibrasi).
                    // Jangan kirim 0.0 saat key tidak tersedia agar fokus tak salah dianggap infinity.
                    val raw = result.get(CaptureResult.LENS_FOCUS_DISTANCE)
                    if (raw != null && raw.isFinite() && raw >= 0f) {
                        focusDiopterSink?.invoke(raw)
                        listener.onWideFocusDistanceChanged(raw)
                    }
                }

                if ((captureTimingEnabled || eisEnabledForCaptureTiming) && slot.session === session) {
                    val sensorTs = result.get(CaptureResult.SENSOR_TIMESTAMP)
                    if (sensorTs != null) {
                        listener.onCameraCaptureTiming(
                            slot.lens,
                            sensorTs,
                            result.get(CaptureResult.SENSOR_ROLLING_SHUTTER_SKEW) ?: -1L,
                            result.get(CaptureResult.SENSOR_EXPOSURE_TIME) ?: -1L,
                            result.get(CaptureResult.SENSOR_FRAME_DURATION) ?: -1L
                        )
                    }
                }

                val stillState = pendingStillCapture
                if (stillState != null &&
                    stillState.targetLens == slot.lens &&
                    slot.session === session &&
                    stillState.phase == StillCapturePhase.WAITING_PREVIEW_SETTLE
                ) {
                    stillState.settledFrames++
                    if (stillState.settledFrames >= 2) {
                        triggerArmedStillRequestLocked(slot, stillState)
                    }
                }
            }
        }
        slot.captureCallback = captureCallback

        try {
            val sessionCallback = object : CameraCaptureSession.StateCallback() {
                override fun onConfigured(session: CameraCaptureSession) {
                    if (!isStarted || slot.isClosing || slot.device !== camera || !surface.isValid) {
                        try {
                            session.close()
                        } catch (_: Exception) {
                        }
                        return
                    }

                    slot.session = session
                    listener.onCameraSessionArmed(slot.lens, cameraId, slot.sensorOrientation)
                    val stillState = pendingStillCapture
                    if (stillState != null &&
                        stillState.targetLens == slot.lens &&
                        stillState.phase == StillCapturePhase.WAITING_STILL_SESSION
                    ) {
                        stillState.phase = StillCapturePhase.WAITING_PREVIEW_SETTLE
                    }
                    updateRepeatingRequest(slot)
                }

                override fun onConfigureFailed(session: CameraCaptureSession) {
                    Log.e(TAG, "CaptureSession onConfigureFailed for ${slot.lens} (ID $cameraId)")
                    handleConfigureFailed(slot)
                }
            }

            val outputs = mutableListOf(surface)
            if (isPhotoModeActive && slot.stillJpegArmed) {
                ensureJpegImageReader(slot)?.surface?.let { jpegSurface ->
                    if (jpegSurface.isValid) {
                        outputs.add(jpegSurface)
                    }
                }
            } else {
                closeImageReader(slot)
            }
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.P) {
                val handler = backgroundHandler
                val executor = Executor { command ->
                    if (handler != null) handler.post(command) else command.run()
                }
                val config = SessionConfiguration(
                    SessionConfiguration.SESSION_REGULAR,
                    outputs.map { OutputConfiguration(it) },
                    executor,
                    sessionCallback
                )
                camera.createCaptureSession(config)
            } else {
                @Suppress("DEPRECATION")
                camera.createCaptureSession(outputs, sessionCallback, backgroundHandler)
            }
        } catch (e: CameraAccessException) {
            Log.e(TAG, "CameraAccessException creating session for $cameraId", e)
        } catch (e: IllegalStateException) {
            Log.w(TAG, "CameraDevice closed while creating session for $cameraId", e)
        }
    }

    private fun updateRepeatingRequest(slot: CameraSlot) {
        val session = slot.session ?: return
        val request = buildPreviewRequest(slot) ?: return
        try {
            session.setRepeatingRequest(request, slot.captureCallback, backgroundHandler)
        } catch (e: CameraAccessException) {
            Log.e(TAG, "Failed updating repeating request for ${slot.cameraId}", e)
        } catch (e: IllegalStateException) {
            Log.w(TAG, "Session closed updating repeating request for ${slot.cameraId}", e)
        }
    }

    private fun buildPreviewRequest(
        slot: CameraSlot,
        afTriggerMode: Int = CaptureRequest.CONTROL_AF_TRIGGER_IDLE
    ): CaptureRequest? {
        val surface = slot.surface ?: return null
        if (!surface.isValid || slot.isClosing) return null
        return buildConfiguredRequest(
            slot = slot,
            template = CameraDevice.TEMPLATE_PREVIEW,
            targets = listOf(surface),
            afTriggerMode = afTriggerMode,
            isStillCapture = false
        )
    }

    private fun buildStillCaptureRequest(slot: CameraSlot, jpegSurface: Surface): CaptureRequest? {
        if (!jpegSurface.isValid || slot.isClosing) return null
        return buildConfiguredRequest(
            slot = slot,
            template = CameraDevice.TEMPLATE_STILL_CAPTURE,
            targets = listOf(jpegSurface),
            afTriggerMode = CaptureRequest.CONTROL_AF_TRIGGER_IDLE,
            isStillCapture = true
        )
    }

    private fun buildConfiguredRequest(
        slot: CameraSlot,
        template: Int,
        targets: List<Surface>,
        afTriggerMode: Int,
        isStillCapture: Boolean
    ): CaptureRequest? {
        val camera = slot.device ?: return null
        val characteristics = slot.characteristics ?: return null
        if (slot.isClosing || targets.isEmpty()) return null

        // Manual controls now available for both photo and video modes
        val manualExp = manualExposureTimeNs
        val manualIsoVal = manualIso
        val isManualAe = manualExp != null || manualIsoVal != null
        val manualWb = manualWbKelvin
        val manualFocus = if (slot.lens == Lens.WIDE) manualFocusDistance else null

        val expRange = characteristics.get(CameraCharacteristics.SENSOR_INFO_EXPOSURE_TIME_RANGE)
        val isoRange = characteristics.get(CameraCharacteristics.SENSOR_INFO_SENSITIVITY_RANGE)

        // Shutter Priority / ISO Priority logic using last metered EV
        // When one is manual and the other is auto, compute the auto one to preserve EV
        val clampedPair = if (isManualAe) {
            val rawExp = manualExp
            val rawIso = manualIsoVal
            when {
                // Both manual: use as-is (clamped to sensor ranges)
                rawExp != null && rawIso != null -> {
                    val exp = if (expRange != null) rawExp.coerceIn(expRange.lower, expRange.upper) else rawExp
                    val iso = if (isoRange != null) rawIso.coerceIn(isoRange.lower, isoRange.upper) else rawIso
                    exp to iso
                }
                // Shutter Priority: manual shutter, auto ISO
                rawExp != null -> {
                    val exp = if (expRange != null) rawExp.coerceIn(expRange.lower, expRange.upper) else rawExp
                    val ev = lastMeteredEv
                    val iso = if (ev > 0L && exp > 0L) {
                        (ev / exp).toInt().coerceIn(isoRange?.lower ?: 25, isoRange?.upper ?: 3200)
                    } else {
                        (isoRange?.lower ?: 100).coerceAtLeast(FALLBACK_MANUAL_ISO)
                    }
                    exp to iso
                }
                // ISO Priority: manual ISO, auto shutter
                rawIso != null -> {
                    val iso = if (isoRange != null) rawIso.coerceIn(isoRange.lower, isoRange.upper) else rawIso
                    val ev = lastMeteredEv
                    val exp = if (ev > 0L && iso > 0) {
                        (ev / iso).toLong().coerceIn(expRange?.lower ?: 1_000L, expRange?.upper ?: 1_000_000_000L)
                    } else {
                        (expRange?.lower ?: FALLBACK_MANUAL_EXPOSURE_NS).coerceAtLeast(FALLBACK_MANUAL_EXPOSURE_NS)
                    }
                    exp to iso
                }
                else -> null to null
            }
        } else {
            null to null
        }

        // Adaptive EIS exposure cap (video recording only). If AE is metering a shutter
        // longer than the cap while ISO still has headroom (<1600), shift to a shorter
        // exposure and raise ISO to preserve the exposure value. In dark scenes the
        // required ISO would exceed 1600, so the cap is not engaged and AE may lengthen
        // the exposure normally.
        if (eisCaptureEnabled && isRecordingActive && !isPhotoModeActive && !isManualAe && !isCalibrationModeActive) {
            if (slot.eisCapIso <= 0 &&
                slot.lastAeExposureNs > EIS_EXPOSURE_CAP_MAX_NS &&
                slot.lastAeIso in 1 until EIS_EXPOSURE_CAP_ISO_LIMIT
            ) {
                val requiredIso = (
                    slot.lastAeIso.toDouble() *
                        slot.lastAeExposureNs.toDouble() /
                        EIS_EXPOSURE_CAP_NS.toDouble()
                    ).roundToInt()
                val isoMin = isoRange?.lower ?: 1
                if (requiredIso in isoMin..EIS_EXPOSURE_CAP_ISO_LIMIT) {
                    slot.eisCapIso = requiredIso
                }
            }
        } else {
            slot.eisCapIso = 0
        }
        val eisCapActive = slot.eisCapIso > 0
        val eisCapExposureNs = if (eisCapActive) {
            if (expRange != null) {
                EIS_EXPOSURE_CAP_NS.coerceIn(expRange.lower, expRange.upper)
            } else {
                EIS_EXPOSURE_CAP_NS
            }
        } else {
            0L
        }
        val eisCapIso = if (eisCapActive) {
            val upper = minOf(isoRange?.upper ?: EIS_EXPOSURE_CAP_ISO_LIMIT, EIS_EXPOSURE_CAP_ISO_LIMIT)
            val lower = isoRange?.lower ?: 1
            slot.eisCapIso.coerceIn(lower, upper)
        } else {
            0
        }

        val clampedExp = clampedPair.first
        val clampedIso = clampedPair.second
        val fpsRange = if (clampedExp != null && clampedExp > 33_333_333L) {
            selectSlowShutterFpsRange(characteristics)
        } else {
            selectTargetFpsRange(characteristics, targetFps)
        }
        val isDisplayedLens = if (slot.lens == Lens.WIDE) {
            (currentZoomForIsp >= 1.0f) || (targetZoomHintForIsp >= 1.0f)
        } else {
            isUltraIspWarmNeeded(currentZoomForIsp, targetZoomHintForIsp)
        }
        val boost = fpsBoostEnabled

        return camera.createCaptureRequest(template).apply {
            targets.forEach { addTarget(it) }
            set(CaptureRequest.CONTROL_MODE, CaptureRequest.CONTROL_MODE_AUTO)
            set(CaptureRequest.CONTROL_SCENE_MODE, CaptureRequest.CONTROL_SCENE_MODE_DISABLED)
            set(CaptureRequest.CONTROL_AE_TARGET_FPS_RANGE, fpsRange)
            if (isStillCapture) {
                set(CaptureRequest.JPEG_QUALITY, 98.toByte())
                set(CaptureRequest.JPEG_ORIENTATION, slot.sensorOrientation)
            }

            // Always disable Face Detection so CamX does not allocate FD buffers
            val faceDetectModes = characteristics.get(
                CameraCharacteristics.STATISTICS_INFO_AVAILABLE_FACE_DETECT_MODES
            )
            if (faceDetectModes == null ||
                faceDetectModes.contains(CaptureRequest.STATISTICS_FACE_DETECT_MODE_OFF)
            ) {
                set(
                    CaptureRequest.STATISTICS_FACE_DETECT_MODE,
                    CaptureRequest.STATISTICS_FACE_DETECT_MODE_OFF
                )
            }

            // Always disable hardware EIS/OIS to prevent frame latency spikes and ISP interference
            // with our software Gyro-EIS pipeline
            val videoStabModes = characteristics.get(
                CameraCharacteristics.CONTROL_AVAILABLE_VIDEO_STABILIZATION_MODES
            )
            if (videoStabModes?.contains(CaptureRequest.CONTROL_VIDEO_STABILIZATION_MODE_OFF) == true) {
                set(CaptureRequest.CONTROL_VIDEO_STABILIZATION_MODE, CaptureRequest.CONTROL_VIDEO_STABILIZATION_MODE_OFF)
                slot.appliedVideoStabilizationMode = CaptureRequest.CONTROL_VIDEO_STABILIZATION_MODE_OFF
            } else {
                slot.appliedVideoStabilizationMode = null
            }
            val oisModes: Any? = characteristics.get(
                CameraCharacteristics.LENS_INFO_AVAILABLE_OPTICAL_STABILIZATION
            )
            val hasOis = if (oisModes is Boolean) {
                oisModes
            } else if (oisModes is IntArray) {
                oisModes.isNotEmpty()
            } else {
                false
            }
            if (hasOis) {
                set(CaptureRequest.LENS_OPTICAL_STABILIZATION_MODE, CaptureRequest.LENS_OPTICAL_STABILIZATION_MODE_OFF)
                slot.appliedOpticalStabilizationMode = CaptureRequest.LENS_OPTICAL_STABILIZATION_MODE_OFF
            } else {
                slot.appliedOpticalStabilizationMode = null
            }

            val nrModes = characteristics.get(
                CameraCharacteristics.NOISE_REDUCTION_AVAILABLE_NOISE_REDUCTION_MODES
            )
            val edgeModes = characteristics.get(CameraCharacteristics.EDGE_AVAILABLE_EDGE_MODES)
            val shadingModes = characteristics.get(CameraCharacteristics.SHADING_AVAILABLE_MODES)
            val aberrationModes = characteristics.get(
                CameraCharacteristics.COLOR_CORRECTION_AVAILABLE_ABERRATION_MODES
            )

            if (boost) {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                    set(CaptureRequest.CONTROL_ENABLE_ZSL, false)
                }

                if (isDisplayedLens) {
                    if (nrModes?.contains(CaptureRequest.NOISE_REDUCTION_MODE_FAST) == true) {
                        set(CaptureRequest.NOISE_REDUCTION_MODE, CaptureRequest.NOISE_REDUCTION_MODE_FAST)
                    }
                    if (edgeModes?.contains(CaptureRequest.EDGE_MODE_FAST) == true) {
                        set(CaptureRequest.EDGE_MODE, CaptureRequest.EDGE_MODE_FAST)
                    }
                } else {
                    when {
                        nrModes?.contains(CaptureRequest.NOISE_REDUCTION_MODE_OFF) == true -> {
                            set(CaptureRequest.NOISE_REDUCTION_MODE, CaptureRequest.NOISE_REDUCTION_MODE_OFF)
                        }
                        nrModes?.contains(CaptureRequest.NOISE_REDUCTION_MODE_FAST) == true -> {
                            set(CaptureRequest.NOISE_REDUCTION_MODE, CaptureRequest.NOISE_REDUCTION_MODE_FAST)
                        }
                    }
                    when {
                        edgeModes?.contains(CaptureRequest.EDGE_MODE_OFF) == true -> {
                            set(CaptureRequest.EDGE_MODE, CaptureRequest.EDGE_MODE_OFF)
                        }
                        edgeModes?.contains(CaptureRequest.EDGE_MODE_FAST) == true -> {
                            set(CaptureRequest.EDGE_MODE, CaptureRequest.EDGE_MODE_FAST)
                        }
                    }
                }

                if (shadingModes?.contains(CaptureRequest.SHADING_MODE_FAST) == true) {
                    set(CaptureRequest.SHADING_MODE, CaptureRequest.SHADING_MODE_FAST)
                }
                if (aberrationModes?.contains(CaptureRequest.COLOR_CORRECTION_ABERRATION_MODE_FAST) == true) {
                    set(
                        CaptureRequest.COLOR_CORRECTION_ABERRATION_MODE,
                        CaptureRequest.COLOR_CORRECTION_ABERRATION_MODE_FAST
                    )
                }
            } else {
                when {
                    nrModes?.contains(CaptureRequest.NOISE_REDUCTION_MODE_HIGH_QUALITY) == true -> {
                        set(
                            CaptureRequest.NOISE_REDUCTION_MODE,
                            CaptureRequest.NOISE_REDUCTION_MODE_HIGH_QUALITY
                        )
                    }
                    nrModes?.contains(CaptureRequest.NOISE_REDUCTION_MODE_FAST) == true -> {
                        set(CaptureRequest.NOISE_REDUCTION_MODE, CaptureRequest.NOISE_REDUCTION_MODE_FAST)
                    }
                }
                when {
                    edgeModes?.contains(CaptureRequest.EDGE_MODE_HIGH_QUALITY) == true -> {
                        set(CaptureRequest.EDGE_MODE, CaptureRequest.EDGE_MODE_HIGH_QUALITY)
                    }
                    edgeModes?.contains(CaptureRequest.EDGE_MODE_FAST) == true -> {
                        set(CaptureRequest.EDGE_MODE, CaptureRequest.EDGE_MODE_FAST)
                    }
                }
                when {
                    shadingModes?.contains(CaptureRequest.SHADING_MODE_HIGH_QUALITY) == true -> {
                        set(CaptureRequest.SHADING_MODE, CaptureRequest.SHADING_MODE_HIGH_QUALITY)
                    }
                    shadingModes?.contains(CaptureRequest.SHADING_MODE_FAST) == true -> {
                        set(CaptureRequest.SHADING_MODE, CaptureRequest.SHADING_MODE_FAST)
                    }
                }
                when {
                    aberrationModes?.contains(CaptureRequest.COLOR_CORRECTION_ABERRATION_MODE_HIGH_QUALITY) == true -> {
                        set(
                            CaptureRequest.COLOR_CORRECTION_ABERRATION_MODE,
                            CaptureRequest.COLOR_CORRECTION_ABERRATION_MODE_HIGH_QUALITY
                        )
                    }
                    aberrationModes?.contains(CaptureRequest.COLOR_CORRECTION_ABERRATION_MODE_FAST) == true -> {
                        set(
                            CaptureRequest.COLOR_CORRECTION_ABERRATION_MODE,
                            CaptureRequest.COLOR_CORRECTION_ABERRATION_MODE_FAST
                        )
                    }
                }
            }

            val afModes = characteristics.get(CameraCharacteristics.CONTROL_AF_AVAILABLE_MODES)
            // Wide (ID "0") selalu AF (foto/kalibrasi: CONTINUOUS_PICTURE, video: CONTINUOUS_VIDEO)
            // meskipun user sedang di lensa 0.6x, agar diopter fokus tetap terbaca untuk parallax.
            val preferPictureAf = isPhotoModeActive || isCalibrationModeActive
            when {
                manualFocus != null -> {
                    val maxDiopter = characteristics.get(
                        CameraCharacteristics.LENS_INFO_MINIMUM_FOCUS_DISTANCE
                    ) ?: 0f
                    set(CaptureRequest.CONTROL_AF_MODE, CaptureRequest.CONTROL_AF_MODE_OFF)
                    set(CaptureRequest.LENS_FOCUS_DISTANCE, manualFocus.coerceIn(0f, maxDiopter))
                }
                preferPictureAf &&
                    afModes?.contains(CaptureRequest.CONTROL_AF_MODE_CONTINUOUS_PICTURE) == true -> {
                    set(
                        CaptureRequest.CONTROL_AF_MODE,
                        CaptureRequest.CONTROL_AF_MODE_CONTINUOUS_PICTURE
                    )
                }
                afModes?.contains(CaptureRequest.CONTROL_AF_MODE_CONTINUOUS_VIDEO) == true -> {
                    set(
                        CaptureRequest.CONTROL_AF_MODE,
                        CaptureRequest.CONTROL_AF_MODE_CONTINUOUS_VIDEO
                    )
                }
                afModes?.contains(CaptureRequest.CONTROL_AF_MODE_CONTINUOUS_PICTURE) == true -> {
                    set(
                        CaptureRequest.CONTROL_AF_MODE,
                        CaptureRequest.CONTROL_AF_MODE_CONTINUOUS_PICTURE
                    )
                }
                else -> {
                    set(CaptureRequest.CONTROL_AF_MODE, CaptureRequest.CONTROL_AF_MODE_OFF)
                }
            }

            if (eisCapActive && eisCapExposureNs > 0L && eisCapIso > 0) {
                // EIS adaptive cap: shorter exposure, ISO raised to preserve brightness.
                set(CaptureRequest.CONTROL_AE_MODE, CaptureRequest.CONTROL_AE_MODE_OFF)
                set(CaptureRequest.SENSOR_EXPOSURE_TIME, eisCapExposureNs)
                set(CaptureRequest.SENSOR_SENSITIVITY, eisCapIso)
                val maxFrameDur =
                    characteristics.get(CameraCharacteristics.SENSOR_INFO_MAX_FRAME_DURATION)
                        ?: 1_000_000_000L
                val frameDur = maxOf(eisCapExposureNs, 33_333_333L).coerceAtMost(maxFrameDur)
                set(CaptureRequest.SENSOR_FRAME_DURATION, frameDur)
            } else if (isManualAe && clampedExp != null && clampedIso != null) {
                set(CaptureRequest.CONTROL_AE_MODE, CaptureRequest.CONTROL_AE_MODE_OFF)
                set(CaptureRequest.SENSOR_EXPOSURE_TIME, clampedExp)
                set(CaptureRequest.SENSOR_SENSITIVITY, clampedIso)
                val maxFrameDur =
                    characteristics.get(CameraCharacteristics.SENSOR_INFO_MAX_FRAME_DURATION)
                        ?: 1_000_000_000L
                val frameDur = maxOf(clampedExp, 33_333_333L).coerceAtMost(maxFrameDur)
                set(CaptureRequest.SENSOR_FRAME_DURATION, frameDur)
            } else {
                // Action Mode: limit max exposure time to 8ms (1/125s) with ISO up to 3200
                // when shutter is in Auto mode, to prevent motion blur during running.
                if (isActionModeEnabled && !isManualAe) {
                    set(CaptureRequest.CONTROL_AE_MODE, CaptureRequest.CONTROL_AE_MODE_OFF)
                    val maxExposureNs = 8_000_000L  // 8ms = 1/125s
                    val clampedExposure = if (expRange != null) maxExposureNs.coerceIn(expRange.lower, expRange.upper) else maxExposureNs
                    set(CaptureRequest.SENSOR_EXPOSURE_TIME, clampedExposure)
                    val maxIso = 3200
                    val clampedIso = if (isoRange != null) maxIso.coerceIn(isoRange.lower, isoRange.upper) else maxIso
                    set(CaptureRequest.SENSOR_SENSITIVITY, clampedIso)
                    val maxFrameDur =
                        characteristics.get(CameraCharacteristics.SENSOR_INFO_MAX_FRAME_DURATION)
                            ?: 1_000_000_000L
                    val frameDur = maxOf(clampedExposure, 33_333_333L).coerceAtMost(maxFrameDur)
                    set(CaptureRequest.SENSOR_FRAME_DURATION, frameDur)
                } else {
                    set(CaptureRequest.CONTROL_AE_MODE, CaptureRequest.CONTROL_AE_MODE_ON)
                    // Exposure compensation (EV) converted using each sensor's CONTROL_AE_COMPENSATION_STEP
                    val aeStep = characteristics.get(CameraCharacteristics.CONTROL_AE_COMPENSATION_STEP)
                    val aeRange = characteristics.get(CameraCharacteristics.CONTROL_AE_COMPENSATION_RANGE)
                    if (aeStep != null && aeRange != null && aeStep.toFloat() > 0f) {
                        val index = (targetEvStops / aeStep.toFloat())
                            .roundToInt()
                            .coerceIn(aeRange.lower, aeRange.upper)
                        set(CaptureRequest.CONTROL_AE_EXPOSURE_COMPENSATION, index)
                    }
                }
            }

            if (manualWb != null) {
                set(CaptureRequest.CONTROL_AWB_MODE, CaptureRequest.CONTROL_AWB_MODE_OFF)
                set(
                    CaptureRequest.COLOR_CORRECTION_MODE,
                    CaptureRequest.COLOR_CORRECTION_MODE_TRANSFORM_MATRIX
                )
                set(
                    CaptureRequest.COLOR_CORRECTION_GAINS,
                    computeColorCorrectionGainsForKelvin(manualWb)
                )
            } else {
                set(CaptureRequest.CONTROL_AWB_MODE, CaptureRequest.CONTROL_AWB_MODE_AUTO)
                set(
                    CaptureRequest.COLOR_CORRECTION_MODE,
                    if (boost) {
                        CaptureRequest.COLOR_CORRECTION_MODE_FAST
                    } else {
                        CaptureRequest.COLOR_CORRECTION_MODE_HIGH_QUALITY
                    }
                )
            }

            // Torch on Wide (ID "0") stays active across 1.0x and 0.6x in Dual-ISP mode
            if (slot.lens == Lens.WIDE) {
                val hasFlash =
                    characteristics.get(CameraCharacteristics.FLASH_INFO_AVAILABLE) == true
                if (hasFlash) {
                    set(
                        CaptureRequest.FLASH_MODE,
                        if (isTorchEnabled) {
                            CaptureRequest.FLASH_MODE_TORCH
                        } else {
                            CaptureRequest.FLASH_MODE_OFF
                        }
                    )
                }
            }

            if (!isManualAe) {
                slot.aeRegions?.let { regions ->
                    if (regions.isNotEmpty()) {
                        set(CaptureRequest.CONTROL_AE_REGIONS, regions)
                    }
                }
            }

            if (slot.lens == Lens.WIDE && manualFocus == null) {
                slot.afRegions?.let { regions ->
                    if (regions.isNotEmpty()) {
                        set(CaptureRequest.CONTROL_AF_REGIONS, regions)
                    }
                }
                set(CaptureRequest.CONTROL_AF_TRIGGER, afTriggerMode)
            }

            if (slot.lens == Lens.ULTRAWIDE) {
                val appliedUltraZoom = lockUltrawideFullFovToBuilder(this, characteristics)
                setTag(appliedUltraZoom)
            } else {
                val desiredZoomRatio = when {
                    isCalibrationModeActive -> 1.0f
                    isStillCapture -> currentZoomForIsp.coerceAtLeast(1.0f)
                    else -> appliedWideIspZoom
                }
                val appliedZoomRatio = applyIspZoomToBuilder(this, characteristics, desiredZoomRatio)
                setTag(appliedZoomRatio)
            }
        }.build()
    }

    private fun lockUltrawideFullFovToBuilder(
        builder: CaptureRequest.Builder,
        characteristics: CameraCharacteristics
    ): Float {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.P) {
            try {
                builder.set(
                    CaptureRequest.DISTORTION_CORRECTION_MODE,
                    CaptureRequest.DISTORTION_CORRECTION_MODE_OFF
                )
            } catch (_: Exception) {
            }
        }
        characteristics.get(CameraCharacteristics.SENSOR_INFO_ACTIVE_ARRAY_SIZE)?.let { activeArray ->
            try {
                builder.set(CaptureRequest.SCALER_CROP_REGION, activeArray)
            } catch (_: Exception) {
            }
        }
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            try {
                builder.set(CaptureRequest.CONTROL_ZOOM_RATIO, 1.0f)
            } catch (_: Exception) {
            }
        }
        return 1.0f
    }

    private fun applyIspZoomToBuilder(
        builder: CaptureRequest.Builder,
        characteristics: CameraCharacteristics,
        desiredRatio: Float
    ): Float {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            val range = characteristics.get(CameraCharacteristics.CONTROL_ZOOM_RATIO_RANGE)
            if (range != null) {
                val clamped = desiredRatio.coerceIn(range.lower, range.upper)
                builder.set(CaptureRequest.CONTROL_ZOOM_RATIO, clamped)
                return clamped
            }
        }
        val activeArray = characteristics.get(CameraCharacteristics.SENSOR_INFO_ACTIVE_ARRAY_SIZE)
        if (activeArray != null && desiredRatio > 1.005f) {
            val cropW = (activeArray.width() / desiredRatio).roundToInt().coerceIn(2, activeArray.width())
            val cropH = (activeArray.height() / desiredRatio).roundToInt().coerceIn(2, activeArray.height())
            val left = activeArray.left + (activeArray.width() - cropW) / 2
            val top = activeArray.top + (activeArray.height() - cropH) / 2
            builder.set(CaptureRequest.SCALER_CROP_REGION, Rect(left, top, left + cropW, top + cropH))
            return activeArray.width().toFloat() / cropW.toFloat()
        } else if (activeArray != null) {
            builder.set(CaptureRequest.SCALER_CROP_REGION, activeArray)
        }
        return 1.0f
    }

    private fun computeMeteringRectangle(
        normX: Float,
        normY: Float,
        effectiveScale: Float,
        sensorOrientation: Int,
        characteristics: CameraCharacteristics
    ): MeteringRectangle? {
        val activeArray =
            characteristics.get(CameraCharacteristics.SENSOR_INFO_ACTIVE_ARRAY_SIZE) ?: return null

        val ux = ((normX - 0.5f) / effectiveScale + 0.5f).coerceIn(0f, 1f)
        val uy = ((normY - 0.5f) / effectiveScale + 0.5f).coerceIn(0f, 1f)

        val sx: Float
        val sy: Float
        when (sensorOrientation) {
            90 -> {
                sx = uy
                sy = 1f - ux
            }
            180 -> {
                sx = 1f - ux
                sy = 1f - uy
            }
            270 -> {
                sx = 1f - uy
                sy = ux
            }
            else -> {
                sx = ux
                sy = uy
            }
        }

        val sensorW = activeArray.width().toFloat()
        val sensorH = activeArray.height().toFloat()
        val streamAspect = if (currentStreamSize.height > 0) {
            currentStreamSize.width.toFloat() / currentStreamSize.height.toFloat()
        } else {
            16f / 9f
        }
        val sensorAspect = if (sensorH > 0f) sensorW / sensorH else streamAspect

        val visibleW: Float
        val visibleH: Float
        val offsetX: Float
        val offsetY: Float
        if (sensorAspect < streamAspect) {
            visibleW = sensorW
            visibleH = sensorW / streamAspect
            offsetX = 0f
            offsetY = (sensorH - visibleH) * 0.5f
        } else {
            visibleH = sensorH
            visibleW = sensorH * streamAspect
            offsetX = (sensorW - visibleW) * 0.5f
            offsetY = 0f
        }

        val centerX = (activeArray.left + offsetX + sx * visibleW).roundToInt()
        val centerY = (activeArray.top + offsetY + sy * visibleH).roundToInt()
        val halfBox = (min(visibleW, visibleH) * 0.08f).roundToInt().coerceAtLeast(32)

        val left = (centerX - halfBox).coerceIn(activeArray.left, activeArray.right - 2)
        val top = (centerY - halfBox).coerceIn(activeArray.top, activeArray.bottom - 2)
        val right = (centerX + halfBox).coerceIn(left + 2, activeArray.right)
        val bottom = (centerY + halfBox).coerceIn(top + 2, activeArray.bottom)

        return MeteringRectangle(
            left,
            top,
            right - left,
            bottom - top,
            MeteringRectangle.METERING_WEIGHT_MAX - 1
        )
    }

    private fun onSlotStreamingStarted(slot: CameraSlot) {
        if (!isStarted) return
        if (pendingStillCapture != null) return
        if (isActionModeEnabled || isActionModeBlockingWide) return
        if (operatingMode != OperatingMode.DETECTING) return

        val otherSlot = if (slot.lens == Lens.WIDE) ultraSlot else wideSlot
        if (otherSlot.cameraId != null) {
            when {
                !otherSlot.isBusyOrOpen() -> openSlot(otherSlot)
                otherSlot.device != null && otherSlot.session == null && !otherSlot.isClosing -> {
                    createPreviewSession(otherSlot)
                }
                otherSlot.isStreaming -> activateDualIspMode()
            }
        } else if (slot.lens == Lens.WIDE) {
            switchToFastHotSwapMode(targetLens = Lens.WIDE, reason = "No ultrawide sensor")
        }
    }

    private fun activateDualIspMode() {
        operatingMode = OperatingMode.DUAL_ISP_INSTANT
        Log.i(TAG, "Dual-ISP Instant mode ACTIVE at ${currentStreamSize.width}x${currentStreamSize.height}@${targetFps}fps")
        listener.onOperatingModeChanged(operatingMode, currentStreamSize)
    }

    private fun handleConfigureFailed(slot: CameraSlot) {
        if (!isStarted) return

        val stillState = pendingStillCapture
        if (stillState != null &&
            stillState.targetLens == slot.lens &&
            stillState.phase == StillCapturePhase.WAITING_STILL_SESSION
        ) {
            Log.w(TAG, "Still JPEG session configure failed for ${slot.lens}; restoring preview & GL fallback")
            finishStillCaptureLocked(stillState, null, slot.sensorOrientation, restoreDual = true)
            return
        }

        if (operatingMode == OperatingMode.DETECTING && slot.lens == Lens.ULTRAWIDE) {
            if (!isPhotoModeActive && !triedDual720pFallback) {
                // ISP bandwidth may reject dual 1080p; try dual 1280x720 before Fast Hot-Swap
                triedDual720pFallback = true
                currentStreamSize = SIZE_720P
                Log.w(TAG, "Dual 1080p configure failed; retrying Dual Concurrent Stream at 1280x720")
                listener.onStreamSizeChanged(currentStreamSize)
                if (wideSlot.device != null && !wideSlot.isClosing) {
                    wideSlot.isStreaming = false
                    createPreviewSession(wideSlot)
                }
                if (ultraSlot.device != null && !ultraSlot.isClosing) {
                    ultraSlot.isStreaming = false
                    createPreviewSession(ultraSlot)
                }
                return
            }

            // Dual 720p also failed; fall back to Fast Hot-Swap at 1920x1080
            if (ultraSlot.device != null && !ultraSlot.isClosing) {
                closeSlotFast(ultraSlot)
            }
            switchToFastHotSwapMode(
                targetLens = hotSwapActiveLens,
                reason = "Dual session configure failed at 720p"
            )
            return
        }

        listener.onCameraError("Konfigurasi sesi gagal untuk ${slot.lens} (ID ${slot.cameraId})")
    }

    private fun switchToFastHotSwapMode(targetLens: Lens, reason: String) {
        Log.w(TAG, "Switching to FAST_HOT_SWAP mode (reason: $reason)")
        operatingMode = OperatingMode.FAST_HOT_SWAP
        currentStreamSize = if (isPhotoModeActive) SIZE_PHOTO_4_3 else preferredStreamSize
        listener.onStreamSizeChanged(currentStreamSize)
        listener.onOperatingModeChanged(operatingMode, currentStreamSize)

        val desiredLens = if (ultrawideCameraId != null) targetLens else Lens.WIDE
        hotSwapActiveLens = desiredLens

        val keepSlot = slotFor(desiredLens)
        val dropSlot = slotFor(if (desiredLens == Lens.WIDE) Lens.ULTRAWIDE else Lens.WIDE)

        if (dropSlot.device != null && !dropSlot.isClosing) {
            hotSwapPendingLens = if (!keepSlot.isBusyOrOpen()) desiredLens else null
            closeSlotFast(dropSlot)
        }

        if (keepSlot.device != null && !keepSlot.isClosing) {
            // Ensure keepSlot runs at preferredStreamSize if we previously dropped to 720p during dual probe
            if ((triedDual720pFallback && preferredStreamSize == SIZE_1080P) || keepSlot.session == null) {
                triedDual720pFallback = (preferredStreamSize == SIZE_720P)
                createPreviewSession(keepSlot)
            }
        } else if (!keepSlot.isBusyOrOpen() && !dropSlot.isClosing) {
            hotSwapPendingLens = null
            openSlot(keepSlot)
        } else {
            hotSwapPendingLens = desiredLens
        }
    }

    private fun closeSlotFast(slot: CameraSlot) {
        closeSessionSafely(slot, abortFirst = true)
        val device = slot.device
        slot.isOpening = false
        slot.isStreaming = false
        if (device == null) {
            slot.isClosing = false
            return
        }
        slot.isClosing = true
        try {
            device.close()
        } catch (e: Exception) {
            Log.w(TAG, "Exception closing ${slot.lens} device", e)
            slot.device = null
            slot.isClosing = false
            checkStopLatchComplete()
        }
    }

    private fun closeSessionSafely(slot: CameraSlot, abortFirst: Boolean) {
        val session = slot.session ?: return
        slot.session = null
        slot.isStreaming = false
        try {
            session.stopRepeating()
        } catch (_: IllegalStateException) {
        } catch (_: CameraAccessException) {
        }
        if (abortFirst) {
            try {
                // Flush queued HAL capture requests immediately (~200ms faster teardown)
                session.abortCaptures()
            } catch (_: IllegalStateException) {
            } catch (_: CameraAccessException) {
            }
        }
        try {
            session.close()
        } catch (_: Exception) {
        }
    }

    private fun selectSlowShutterFpsRange(characteristics: CameraCharacteristics): Range<Int> {
        val ranges = characteristics.get(CameraCharacteristics.CONTROL_AE_AVAILABLE_TARGET_FPS_RANGES)
        if (ranges == null || ranges.isEmpty()) return Range(8, 30)
        return ranges.minWithOrNull(compareBy<Range<Int>> { it.lower }.thenByDescending { it.upper })
            ?: Range(8, 30)
    }

    private fun computeColorCorrectionGainsForKelvin(kelvin: Int): RggbChannelVector {
        val (r55, g55, b55) = kelvinToIlluminantRgb(5500)
        val (rT, gT, bT) = kelvinToIlluminantRgb(kelvin.coerceIn(2300, 7500))
        val relR = (gT / rT) / (g55 / r55)
        val relB = (gT / bT) / (g55 / b55)
        // Anchor neutral 5500K to typical RGGB sensor balance (1.65, 1.0, 1.0, 1.65)
        val gainR = (1.65f * relR).coerceIn(0.65f, 4.0f)
        val gainB = (1.65f * relB).coerceIn(0.65f, 4.2f)
        return RggbChannelVector(gainR, 1.0f, 1.0f, gainB)
    }

    private fun kelvinToIlluminantRgb(kelvin: Int): Triple<Float, Float, Float> {
        val temp = kelvin / 100.0
        val red = if (temp <= 66.0) {
            255.0
        } else {
            (329.698727446 * (temp - 60.0).pow(-0.1332047592)).coerceIn(1.0, 255.0)
        }
        val green = if (temp <= 66.0) {
            (99.4708025861 * ln(temp) - 161.1195681661).coerceIn(1.0, 255.0)
        } else {
            (288.1221695283 * (temp - 60.0).pow(-0.0755148492)).coerceIn(1.0, 255.0)
        }
        val blue = when {
            temp >= 66.0 -> 255.0
            temp <= 19.0 -> 1.0
            else -> (138.5177312231 * ln(temp - 10.0) - 305.0447927307).coerceIn(1.0, 255.0)
        }
        return Triple(red.toFloat(), green.toFloat(), blue.toFloat())
    }

    private fun selectTargetFpsRange(characteristics: CameraCharacteristics, fps: Int): Range<Int> {
        // Lock to 30fps during video recording for consistent shutter speed
        if (isRecordingActive) {
            val fixedRange = Range(30, 30)
            val ranges = characteristics.get(CameraCharacteristics.CONTROL_AE_AVAILABLE_TARGET_FPS_RANGES)
            if (ranges?.contains(fixedRange) == true) return fixedRange
        }
        val ranges = characteristics.get(CameraCharacteristics.CONTROL_AE_AVAILABLE_TARGET_FPS_RANGES)
        val exact = Range(fps, fps)
        if (ranges == null || ranges.isEmpty()) return exact
        if (ranges.contains(exact)) return exact

        val covering = ranges
            .filter { fps in it.lower..it.upper }
            .minWithOrNull(compareBy<Range<Int>> { it.upper }.thenByDescending { it.lower })
        if (covering != null) return covering

        return ranges.filter { it.lower == it.upper && it.upper <= fps }.maxByOrNull { it.upper }
            ?: ranges.minByOrNull { kotlin.math.abs(it.upper - fps) }
            ?: exact
    }

    fun getLensReport(lens: Lens): LensReport {
        val slot = slotFor(lens)
        val chars = slot.characteristics
        val streamSize = currentStreamSize
        val focalLengths = chars
            ?.get(CameraCharacteristics.LENS_INFO_AVAILABLE_FOCAL_LENGTHS)
            ?.toList()
        val focalUsed = focalLengths?.minOrNull()
        val physicalSize = chars?.get(CameraCharacteristics.SENSOR_INFO_PHYSICAL_SIZE)
        val activeArray = chars?.get(CameraCharacteristics.SENSOR_INFO_ACTIVE_ARRAY_SIZE)
        val sensorOrientation = chars?.get(CameraCharacteristics.SENSOR_ORIENTATION)
        val timestampSource = chars?.get(CameraCharacteristics.SENSOR_INFO_TIMESTAMP_SOURCE)

        val resultKeys = chars?.let {
            runCatching { it.availableCaptureResultKeys }.getOrNull()
        }
        val skewInResultKeys = resultKeys?.contains(CaptureResult.SENSOR_ROLLING_SHUTTER_SKEW)
        val exposureInResultKeys = resultKeys?.contains(CaptureResult.SENSOR_EXPOSURE_TIME)
        val frameDurationInResultKeys = resultKeys?.contains(CaptureResult.SENSOR_FRAME_DURATION)

        val fpsRange = if (chars != null) {
            val manual = manualExposureTimeNs
            if (isPhotoModeActive && manual != null && manual > 33_333_333L) {
                selectSlowShutterFpsRange(chars)
            } else {
                selectTargetFpsRange(chars, targetFps)
            }
        } else {
            null
        }

        val cropRect = if (activeArray != null && streamSize.width > 0 && streamSize.height > 0) {
            computeEffectivePreviewCrop(activeArray, streamSize)
        } else {
            null
        }
        val fov = if (physicalSize != null && activeArray != null && cropRect != null &&
            focalUsed != null && focalUsed > 0f
        ) {
            computePortraitHalfFov(physicalSize, activeArray, cropRect, focalUsed, sensorOrientation ?: 90)
        } else {
            null
        }

        val videoStabAvailable = chars
            ?.get(CameraCharacteristics.CONTROL_AVAILABLE_VIDEO_STABILIZATION_MODES)
            ?.toList()
        val oisRaw: Any? = chars?.get(CameraCharacteristics.LENS_INFO_AVAILABLE_OPTICAL_STABILIZATION)
        val oisList = when (oisRaw) {
            is IntArray -> oisRaw.toList()
            is Boolean -> if (oisRaw) listOf(
                CaptureRequest.LENS_OPTICAL_STABILIZATION_MODE_OFF,
                CaptureRequest.LENS_OPTICAL_STABILIZATION_MODE_ON
            ) else emptyList()
            else -> null
        }
        val hasOis = when (oisRaw) {
            is Boolean -> oisRaw
            is IntArray -> oisRaw.isNotEmpty()
            else -> null
        }
        val appliedVideoStab = slot.appliedVideoStabilizationMode ?: run {
            if (videoStabAvailable?.contains(CaptureRequest.CONTROL_VIDEO_STABILIZATION_MODE_OFF) == true) {
                CaptureRequest.CONTROL_VIDEO_STABILIZATION_MODE_OFF
            } else {
                null
            }
        }
        val appliedOis = slot.appliedOpticalStabilizationMode ?: run {
            if (hasOis == true) {
                CaptureRequest.LENS_OPTICAL_STABILIZATION_MODE_OFF
            } else {
                null
            }
        }

        return LensReport(
            lens = lens,
            cameraId = slot.cameraId ?: cameraIdFor(lens),
            focalLengthsMm = focalLengths,
            focalLengthUsedMm = focalUsed,
            physicalSizeMm = physicalSize,
            activeArray = activeArray,
            sensorOrientation = sensorOrientation,
            sensorTimestampSource = timestampSource,
            rollingShutterSkewInResultKeys = skewInResultKeys,
            exposureTimeInResultKeys = exposureInResultKeys,
            frameDurationInResultKeys = frameDurationInResultKeys,
            previewStreamSize = streamSize,
            previewFpsRange = fpsRange,
            previewCropRect = cropRect,
            halfFovPortraitXRad = fov?.first,
            halfFovPortraitYRad = fov?.second,
            controlVideoStabilizationMode = appliedVideoStab,
            lensOpticalStabilizationMode = appliedOis,
            controlVideoStabilizationAvailable = videoStabAvailable,
            hasOpticalStabilization = hasOis,
            lensOpticalStabilizationAvailable = oisList
        )
    }

    private fun computeEffectivePreviewCrop(active: Rect, streamSize: Size): Rect? {
        val activeW = active.width().toFloat()
        val activeH = active.height().toFloat()
        if (activeW <= 0f || activeH <= 0f) return null
        val streamAspect = streamSize.width.toFloat() / streamSize.height.toFloat()
        if (!streamAspect.isFinite() || streamAspect <= 0f) return null

        val cropW: Float
        val cropH: Float
        val activeAspect = activeW / activeH
        if (activeAspect > streamAspect) {
            // Sensor is wider than the preview aspect: full height, crop width.
            cropH = activeH
            cropW = activeH * streamAspect
        } else if (activeAspect < streamAspect) {
            // Sensor is taller/narrower than the preview aspect: full width, crop height.
            cropW = activeW
            cropH = activeW / streamAspect
        } else {
            cropW = activeW
            cropH = activeH
        }

        val left = active.left + ((activeW - cropW) * 0.5f).roundToInt()
        val top = active.top + ((activeH - cropH) * 0.5f).roundToInt()
        val right = (left + cropW.roundToInt()).coerceAtMost(active.right)
        val bottom = (top + cropH.roundToInt()).coerceAtMost(active.bottom)
        if (right - left < 2 || bottom - top < 2) return null
        return Rect(left, top, right, bottom)
    }

    /**
     * Portrait half-FOVs from focal length and the effective preview crop.
     * For 90/270-degree sensors the display's horizontal (portrait X) axis maps
     * to the sensor short side; for 0/180 it maps to the long side.
     */
    private fun computePortraitHalfFov(
        physicalSize: SizeF,
        active: Rect,
        crop: Rect,
        focalLengthMm: Float,
        sensorOrientation: Int
    ): Pair<Float, Float>? {
        val physicalLong = max(physicalSize.width, physicalSize.height)
        val physicalShort = min(physicalSize.width, physicalSize.height)
        val activeLong = max(active.width(), active.height()).toFloat()
        val activeShort = min(active.width(), active.height()).toFloat()
        val cropLong = max(crop.width(), crop.height()).toFloat()
        val cropShort = min(crop.width(), crop.height()).toFloat()
        if (physicalLong <= 0f || physicalShort <= 0f ||
            activeLong <= 0f || activeShort <= 0f || focalLengthMm <= 0f
        ) {
            return null
        }

        val longMm = physicalLong * (cropLong / activeLong)
        val shortMm = physicalShort * (cropShort / activeShort)
        val xAxisIsLong = (sensorOrientation % 180) == 0
        val xMm = if (xAxisIsLong) longMm else shortMm
        val yMm = if (xAxisIsLong) shortMm else longMm
        val halfFovX = atan(xMm / (2f * focalLengthMm))
        val halfFovY = atan(yMm / (2f * focalLengthMm))
        return halfFovX to halfFovY
    }

    private fun slotFor(lens: Lens): CameraSlot =
        if (lens == Lens.WIDE) wideSlot else ultraSlot

    private fun cameraIdFor(lens: Lens): String? =
        if (lens == Lens.WIDE) wideCameraId else ultrawideCameraId

    private fun startBackgroundThread() {
        if (backgroundThread == null) {
            backgroundThread = HandlerThread("Camera2ControllerBg").apply {
                start()
                backgroundHandler = Handler(looper)
            }
        }
    }

    private fun stopBackgroundThread() {
        val thread = backgroundThread ?: return
        thread.quitSafely()
        try {
            thread.join(THREAD_JOIN_TIMEOUT_MS)
        } catch (_: InterruptedException) {
            Thread.currentThread().interrupt()
        } finally {
            backgroundThread = null
            backgroundHandler = null
        }
    }

    companion object {
        private const val TAG = "Camera2Controller"
        const val WIDE_CAMERA_ID = "0"
        private val ULTRAWIDE_PROBE_IDS = listOf("4", "21", "2")
        val SIZE_1080P = Size(1920, 1080)
        val SIZE_720P = Size(1280, 720)
        val SIZE_PHOTO_4_3 = Size(1440, 1080)
        private val WIDE_JPEG_TARGET = Size(4000, 3000)
        private val ULTRA_JPEG_TARGET = Size(3264, 2448)
        private const val STILL_CAPTURE_TIMEOUT_MS = 2600L
        private const val ZOOM_SETTLE_DEBOUNCE_MS = 180L
        private const val ZOOM_REQUEST_THROTTLE_MS = 48L
        // Renderer onZoomSettled is the primary preset-settle trigger. This fallback covers
        // the 380 ms pre-start ISP hold timeout plus the full scaled animation (up to 3000 ms
        // at the highest slider setting) with margin, and is cancelled instantly on settle/drag.
        private const val PRESET_SETTLE_FALLBACK_MS = 1200L
        private const val PRESET_SETTLE_MARGIN_MS = 1000L
        private const val PRESET_SETTLE_TARGET_EPSILON = 0.02f
        private const val WIDE_ISP_RAISE_GRACE_MS = 650L
        private const val PRESET_ANIM_DURATION_MIN_MS = 100L
        private const val PRESET_ANIM_DURATION_MAX_MS = 1500L
        private const val PRESET_SCALED_DURATION_MIN_MS = 80L
        private const val PRESET_SCALED_DURATION_MAX_MS = 3000L
        private const val PRESET_ANIM_DURATION_DEFAULT_MS = 520L
        const val DEFAULT_FPS = 30
        const val FPS_24 = 24
        private const val FALLBACK_MANUAL_EXPOSURE_NS = 16_666_667L
        private const val FALLBACK_MANUAL_ISO = 200
        private const val MAX_IN_USE_RETRIES = 3
        private const val RETRY_DELAY_MS = 60L
        private const val STOP_WAIT_TIMEOUT_MS = 1800L
        private const val THREAD_JOIN_TIMEOUT_MS = 1000L

        // Ultrawide native zoom (0.6x = 16mm equivalent on typical 24mm wide)
        const val MIN_ULTRA_ZOOM = 0.6f

        // Lens Power Management Timers
        private const val IDLE_TIMER_MS = 10_000L       // 10s idle before ultra-low-load standby
        private const val WAKE_UP_TIMER_MS = 1_000L     // 1s wake-up preparation
        private const val COOLDOWN_TIMER_MS = 5_000L    // 5s post-switch cooldown

        // EIS adaptive exposure cap (video recording). Exposure is capped at 12 ms while
        // AE ISO is below 1600; the cap is skipped when preserving brightness would
        // require ISO >= 1600 (very dark scene), allowing AE to lengthen exposure.
        private const val EIS_EXPOSURE_CAP_NS = 12_000_000L
        private const val EIS_EXPOSURE_CAP_MAX_NS = 12_000_000L
        private const val EIS_EXPOSURE_CAP_ISO_LIMIT = 1600
    }
}

package com.fynixar.smoothdualcam

import android.content.Context
import android.graphics.SurfaceTexture
import android.opengl.EGL14
import android.opengl.EGLConfig
import android.opengl.EGLContext
import android.opengl.EGLDisplay
import android.opengl.EGLSurface
import android.opengl.EGLExt
import android.opengl.GLES11Ext
import android.opengl.GLES20
import android.opengl.GLSurfaceView
import android.opengl.Matrix
import android.os.SystemClock
import android.util.AttributeSet
import android.util.Log
import android.util.Size
import android.view.Surface
import android.hardware.SensorEvent
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.nio.FloatBuffer
import java.util.concurrent.CountDownLatch
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicLong
import javax.microedition.khronos.egl.EGL10
import javax.microedition.khronos.egl.EGLConfig as KhronosEglConfig
import javax.microedition.khronos.egl.EGLDisplay as KhronosEglDisplay
import javax.microedition.khronos.opengles.GL10
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.exp
import kotlin.math.ln
import kotlin.math.max
import kotlin.math.min
import kotlin.math.pow
import kotlin.math.roundToInt
import kotlin.math.roundToLong
import kotlin.math.sin
import kotlin.math.sqrt
import kotlin.math.tan
import kotlin.math.tanh
import java.lang.Math
import java.util.Locale

class AspectRatioGlSurfaceView @JvmOverloads constructor(
    context: Context,
    attrs: AttributeSet? = null
) : GLSurfaceView(context, attrs) {

    private var aspectRatioW = 9
    private var aspectRatioH = 16

    fun setPreviewAspectRatio(widthRatio: Int, heightRatio: Int) {
        if (aspectRatioW != widthRatio || aspectRatioH != heightRatio) {
            aspectRatioW = widthRatio
            aspectRatioH = heightRatio
            requestLayout()
        }
    }

    override fun onMeasure(widthMeasureSpec: Int, heightMeasureSpec: Int) {
        val availWidth = MeasureSpec.getSize(widthMeasureSpec)
        val availHeight = MeasureSpec.getSize(heightMeasureSpec)
        if (availWidth <= 0 || availHeight <= 0) {
            super.onMeasure(widthMeasureSpec, heightMeasureSpec)
            return
        }

        // 9:16 portrait in Video Mode; 3:4 portrait in Photo Mode (matching 1440x1080 sensor preview)
        val targetW: Int
        val targetH: Int
        if (availWidth * aspectRatioH <= availHeight * aspectRatioW) {
            targetW = availWidth
            targetH = (availWidth * aspectRatioH.toFloat() / aspectRatioW.toFloat()).roundToInt()
        } else {
            targetH = availHeight
            targetW = (availHeight * aspectRatioW.toFloat() / aspectRatioH.toFloat()).roundToInt()
        }
        setMeasuredDimension(targetW, targetH)
    }
}

data class ParallaxCalibration(
    val farDiopter: Float = 0.15f,
    val farOffsetX: Float = 0.0f,
    val farOffsetY: Float = -0.015f,
    val farScale: Float = 1.68f,
    val nearDiopter: Float = 2.50f,
    val nearOffsetX: Float = 0.0f,
    val nearOffsetY: Float = -0.087f,
    val nearScale: Float = 1.68f
)

/** Snapshot rentang fokus terkalibrasi untuk ditampilkan di panel kalibrasi. */
data class FocusRangeState(
    val smoothedDiopter: Float,
    val clampedDiopter: Float,
    val farDiopter: Float,
    val effectiveNearDiopter: Float,
    val tFocus: Float
)

class SmoothGlRenderer(
    private val glSurfaceView: GLSurfaceView,
    private val onSurfacesReady: (wideSurface: Surface, ultraSurface: Surface) -> Unit,
    private val onRenderedZoomChanged: (renderedZoom: Float, generation: Long) -> Unit
) : GLSurfaceView.Renderer {

    private var programId = 0
    private var texWide = 0
    private var texUltra = 0

    private var aPositionHandle = 0
    private var aSourcePosHandle = 0
    private var aTexCoordHandle = 0
    private var uMvpMatrixHandle = 0
    private var uWideTexMatrixHandle = 0
    private var uUltraTexMatrixHandle = 0
    private var uWideTexHandle = 0
    private var uUltraTexHandle = 0
    private var uRenderModeHandle = 0
    private var uUltraScaleHandle = 0
    private var uUltraOffsetHandle = 0
    private var uWideAlphaHandle = 0
    private var uEdgeFeatherHandle = 0

    @Volatile
    private var stWide: SurfaceTexture? = null
    @Volatile
    private var stUltra: SurfaceTexture? = null
    private var surfaceWide: Surface? = null
    private var surfaceUltra: Surface? = null

    private var viewWidth = 0
    private var viewHeight = 0

    // Public getters for view dimensions
    val viewWidthPx: Int
        get() = viewWidth

    val viewHeightPx: Int
        get() = viewHeight

    @Volatile
    private var currentStreamSize = Size(1920, 1080)
    @Volatile
    private var wideSensorOrientation = 90
    @Volatile
    private var ultraSensorOrientation = 90
    @Volatile
    private var minAllowedZoom: Float = MIN_ZOOM

    // Single unified logarithmic zoom animation state machine
    private val zoomLock = Any()
    private var startLogZoom = ln(DEFAULT_ZOOM)
    private var targetLogZoom = ln(DEFAULT_ZOOM)
    private var renderedLogZoom = ln(DEFAULT_ZOOM)
    private var prevRenderedLogZoom = ln(DEFAULT_ZOOM)
    private var animElapsed = 0.0f
    private var animDuration = 0.0f
    // Immutable easing snapshot captured when an animation starts (guarded by zoomLock).
    private var activeAnimEasing: CubicBezierEasing = CubicBezierEasing.DEFAULT
    // Latest UI-selected curve; immutable reference swapped atomically across threads.
    @Volatile
    private var requestedZoomEasing: CubicBezierEasing = CubicBezierEasing.DEFAULT
    // Latest UI-selected preset animation duration; snapshots are taken under zoomLock.
    @Volatile
    private var presetZoomDurationSec: Float = DEFAULT_PRESET_ZOOM_DURATION_SEC
    private var activeAnimDurationSec: Float = DEFAULT_PRESET_ZOOM_DURATION_SEC
    // Monotonic animation generation token. Incremented atomically whenever a new zoom
    // animation starts, a preset is cancelled by drag/pinch, or zoom state jumps.
    private val animGeneration = AtomicLong(0L)
    @Volatile
    private var isAnimating = false
    private var lastFrameTimeNs = 0L
    // One-way pre-start zoom-out ISP hold latch (guarded by zoomLock).
    // A new generation starts uninitialized; the first step decides once whether to hold at
    // animElapsed == 0f. Once released (confirmed full-FOV or timeout), zoomOutHoldReleased
    // stays true for the remainder of that generation and late ISP results cannot re-arm it.
    private var zoomOutHoldGeneration = -1L
    private var zoomOutHoldInitialized = false
    private var zoomOutHoldActive = false
    private var zoomOutHoldReleased = true
    private var zoomOutHoldStartNs = 0L

    @Volatile
    var renderedZoom: Float = DEFAULT_ZOOM
        private set

    @Volatile
    private var displayedIsUltra: Boolean = false

    private var lastReportedZoomNs = 0L
    private var lastReportedZoom = DEFAULT_ZOOM
    @Volatile
    private var notifiedSettledZoom = true
    // Preset animation settlement state (guarded by zoomLock).
    private var presetAnimationGeneration = -1L
    private var lastSettledGeneration = -1L

    @Volatile
    var focusDiopters: Float = 0.0f
        private set

    @Volatile
    private var hasDiopterTarget = false
    @Volatile
    private var targetDiopter: Float = 0.0f
    @Volatile
    private var hasSmoothedDiopter = false
    @Volatile
    private var smoothedDiopter: Float = 0.0f

    /** Diopter fokus yang sudah dihaluskan (dipakai UI & penguncian acuan kalibrasi). */
    val smoothedFocusDiopters: Float
        get() = focusDiopters

    /** True setelah renderer menerima minimal satu sampel fokus dari sensor Wide. */
    val hasFocusEstimate: Boolean
        get() = hasSmoothedDiopter

    // 2-Point Parallax Calibration + Onion-Skin live preview state
    @Volatile
    var calibration: ParallaxCalibration = ParallaxCalibration()

    @Volatile
    var isCalibrationMode: Boolean = false
        private set

    /** True = Cek Parallax otomatis (mengikuti tFocus), false = Kalibrasi statis per tab. */
    @Volatile
    var isParallaxCheckMode: Boolean = false
        private set

    @Volatile
    var isPhotoMode: Boolean = false

    // EIS State
    @Volatile
    var isEisEnabled: Boolean = true

    /** Returns the maximum allowed zoom for the current mode. */
    fun getMaxZoom(): Float = if (isPhotoMode) MAX_PHOTO_ZOOM else MAX_VIDEO_ZOOM

    /** Returns the full linear zoom span for the current mode (for DURATION slider normalization). */
    fun getFullZoomSpan(): Float = if (isPhotoMode) FULL_ZOOM_SPAN_PHOTO else FULL_ZOOM_SPAN_VIDEO

    /** 
     * Effective EIS state considering mode and zoom level.
     * - Video Mode: follows user's isEisEnabled toggle.
     * - Photo Mode: auto-enabled when renderedZoom > 2.0f (with hysteresis), 
     *   disabled when renderedZoom <= 2.0f.
     */
    private val isEisEffectivelyEnabled: Boolean
        get() {
            if (isPhotoMode) {
                // Hysteresis: enable above 2.02f, disable below 1.98f to avoid flicker at boundary
                return renderedZoom > 2.02f
            }
            return isEisEnabled
        }
    
    // Gyro sensor type tracking for bias compensation
    @Volatile
    private var usingUncalibratedGyro = false

    fun setUsingUncalibratedGyro(usingUncalibrated: Boolean) {
        usingUncalibratedGyro = usingUncalibrated
    }
    
    // Display rotation (0, 90, 180, 270) for gyro axis remapping
    @Volatile
    private var displayRotation = 0

    fun setDisplayRotation(rotation: Int) {
        displayRotation = rotation
    }

    val displayRotationDeg: Int
        get() = displayRotation

    // Gyro lookup offset (tunable, default 0ms - adjust via slider -30..+30ms)
    // EIS target time = SurfaceTexture.timestamp + gyroOffsetNs.
    @Volatile
    private var gyroOffsetNs = 0L

    fun setGyroOffsetNs(offsetNs: Long) {
        gyroOffsetNs = offsetNs.coerceIn(-30_000_000L, 30_000_000L)
    }

    val gyroOffsetNsValue: Long
        get() = gyroOffsetNs
    
    // Per-stream rolling shutter offsets
    fun setRollingShutterOffsetWideNs(offsetNs: Long) {
        rollingShutterOffsetWideNs = offsetNs.coerceIn(-30_000_000L, 30_000_000L)
    }
    
    fun setRollingShutterOffsetUltraNs(offsetNs: Long) {
        rollingShutterOffsetUltraNs = offsetNs.coerceIn(-30_000_000L, 30_000_000L)
    }

    enum class RollTestMode(val metaValue: String, val fixedRollDeg: Float) {
        OFF("off", 0f),
        PLUS_15("+15", 15f),
        MINUS_15("-15", -15f)
    }

    // Debug toggles
    @Volatile
    private var eisRollTestMode = RollTestMode.OFF

    @Volatile
    private var eisRollSignFlip = false

    @Volatile
    private var eisDebugDisableHighPass = false

    fun setEisRollTestMode(mode: RollTestMode) {
        if (eisRollTestMode == mode) return
        eisRollTestMode = mode
        requestRenderSafely()
    }

    val eisRollTestModeValue: String
        get() = eisRollTestMode.metaValue

    /**
     * Debug-only: flips the sign of the roll angle after it has been computed.
     * Translation/shift values are not affected. Default (false) preserves the
     * existing roll direction.
     */
    fun setEisRollSignFlip(flip: Boolean) {
        if (eisRollSignFlip == flip) return
        eisRollSignFlip = flip
        requestRenderSafely()
    }

    val eisRollSignValue: String
        get() = if (eisRollSignFlip) "flipped" else "normal"

    fun setEisDebugDisableHighPass(enabled: Boolean) {
        eisDebugDisableHighPass = enabled
    }

    // ------------------------------------------------------------------
    // Limiter v2.1 is always ON (single normal-mode path), so there is no
    // runtime toggle or state for it.
    // ------------------------------------------------------------------

    // RS v2 (always ON; legacy RS path removed)
    @Volatile
    private var rsV2Enabled = true

    fun setRsV2Enabled(enabled: Boolean) {
        if (rsV2Enabled == enabled) return
        rsV2Enabled = enabled
        resetEisComputationCache()
        requestRenderSafely()
    }

    /** Always 1 (RS v2 is the only path). */
    val rsV2Flag: Int
        get() = 1

    // Dynamic fc is only used by Action Mode. Normal Video Mode uses the
    // constant cutoffs below (no velocity-adaptive envelope).

    // RS_BUDGET is constant 0.08 per spec
    val eisRsBudgetValue: Float
        get() = RS_BUDGET

    // Per-lens, per-axis base cutoffs (Hz), driven by runtime sliders (0.1–2.5).
    // Roll uses dedicated Roll fc values per lens.
    @Volatile
    private var fcWideYaw = LIMITER_V2_FC_WIDE_YAW_DEFAULT
    @Volatile
    private var fcWidePitch = LIMITER_V2_FC_WIDE_PITCH_DEFAULT
    @Volatile
    private var fcWideRoll = LIMITER_V2_FC_WIDE_ROLL_DEFAULT
    @Volatile
    private var fcUltraYaw = LIMITER_V2_FC_ULTRA_YAW_DEFAULT
    @Volatile
    private var fcUltraPitch = LIMITER_V2_FC_ULTRA_PITCH_DEFAULT
    @Volatile
    private var fcUltraRoll = LIMITER_V2_FC_ULTRA_ROLL_DEFAULT

    // DEBUG EIS mode: true = Otomatis (fixed effective cutoffs), false = Manual
    // (slider-driven literal-Hz cutoffs).
    @Volatile
    private var eisAutoMode = false

    fun setEisAutoMode(enabled: Boolean) {
        if (eisAutoMode == enabled) return
        eisAutoMode = enabled
        resetEisComputationCache()
        requestRenderSafely()
    }

    fun setEisFcWide(yawFc: Float, pitchFc: Float, rollFc: Float) {
        fcWideYaw = yawFc.coerceIn(0.1f, 2.5f)
        fcWidePitch = pitchFc.coerceIn(0.1f, 2.5f)
        fcWideRoll = rollFc.coerceIn(0.1f, 2.5f)
    }

    fun setEisFcUltra(yawFc: Float, pitchFc: Float, rollFc: Float) {
        fcUltraYaw = yawFc.coerceIn(0.1f, 2.5f)
        fcUltraPitch = pitchFc.coerceIn(0.1f, 2.5f)
        fcUltraRoll = rollFc.coerceIn(0.1f, 2.5f)
    }

    fun setEisFcRoll(rollFc: Float) {
        // For backward compatibility, applies to active lens
        if (committedIsWide) {
            fcWideRoll = rollFc.coerceIn(0.1f, 2.5f)
        } else {
            fcUltraRoll = rollFc.coerceIn(0.1f, 2.5f)
        }
    }

    private fun normalFcYaw(isWide: Boolean): Float = if (isWide) {
        if (eisAutoMode) AUTO_FC_WIDE_YAW_HZ else fcWideYaw
    } else {
        if (eisAutoMode) AUTO_FC_ULTRA_YAW_HZ else fcUltraYaw
    }

    private fun normalFcPitch(isWide: Boolean): Float = if (isWide) {
        if (eisAutoMode) AUTO_FC_WIDE_PITCH_HZ else fcWidePitch
    } else {
        if (eisAutoMode) AUTO_FC_ULTRA_PITCH_HZ else fcUltraPitch
    }

    private fun normalFcRoll(isWide: Boolean): Float =
        if (eisAutoMode) AUTO_FC_ROLL_HZ else if (isWide) fcWideRoll else fcUltraRoll

    val eisFcWideYawValue: Float get() = fcWideYaw
    val eisFcWidePitchValue: Float get() = fcWidePitch
    val eisFcWideRollValue: Float get() = fcWideRoll
    val eisFcUltraYawValue: Float get() = fcUltraYaw
    val eisFcUltraPitchValue: Float get() = fcUltraPitch
    val eisFcUltraRollValue: Float get() = fcUltraRoll

    // Effective normal-mode values actually applied by the filter (used by meta.txt).
    val eisEffectiveFcWideYawValue: Float get() = normalFcYaw(true)
    val eisEffectiveFcWidePitchValue: Float get() = normalFcPitch(true)
    val eisEffectiveFcUltraYawValue: Float get() = normalFcYaw(false)
    val eisEffectiveFcUltraPitchValue: Float get() = normalFcPitch(false)

    // Per-lens rolling-shutter scale factors (debug calibration).
    @Volatile
    private var wideRsFactor = WIDE_RS_FACTOR_DEFAULT
    @Volatile
    private var ultraRsFactor = ULTRA_RS_FACTOR_DEFAULT

    fun setEisRsFactors(wideFactor: Float, ultraFactor: Float) {
        val w = wideFactor.coerceIn(RS_FACTOR_MIN, RS_FACTOR_MAX)
        val u = ultraFactor.coerceIn(RS_FACTOR_MIN, RS_FACTOR_MAX)
        if (w == wideRsFactor && u == ultraRsFactor) return
        wideRsFactor = w
        ultraRsFactor = u
        // Re-snapshot so the next draw rebuilds the per-strip matrices.
        resetEisComputationCache()
        requestRenderSafely()
    }

    // Action Mode (extreme stabilization with Ultrawide crop)
    @Volatile
    private var isActionModeEnabled = false
    @Volatile
    private var actionCropScale = 1.375f  // Fixed 22mm = 1.375x crop from 16mm Ultrawide
    @Volatile
    private var actionModePendingEnter = false
    @Volatile
    private var actionModePendingExitToWide = false
    @Volatile
    private var actionEnterPrevUltraTs = 0L
    @Volatile
    private var actionExitPrevWideTs = 0L
    @Volatile
    private var actionExitTargetZoom = ACTION_MODE_OUTER_ZOOM
    @Volatile
    var onActionModeUltraReady: (() -> Unit)? = null

    fun setActionModeEnabled(
        enabled: Boolean,
        cropScale: Float,
        targetZoomAfterExit: Float = ACTION_MODE_OUTER_ZOOM
    ) {
        // Action Mode: fixed 1.3x (20mm) crop from 16mm Ultrawide sensor
        val clampedScale = ACTION_MODE_CROP_SCALE
        if (isActionModeEnabled == enabled && actionCropScale == clampedScale && !enabled) {
            // Even when already disabled, ensure exit target zoom if requested
            return
        }
        val wasEnabled = isActionModeEnabled
        isActionModeEnabled = enabled
        actionCropScale = clampedScale

        if (enabled && !wasEnabled) {
            // Entering Action Mode: lock outer zoom to 1.0f, wait for first fresh stUltra frame
            // before switching displayedIsUltra = true or closing wideSlot.
            actionModePendingExitToWide = false
            actionEnterPrevUltraTs = frameTsNsUltra
            actionModePendingEnter = true
            
            // Lock zoom to 1.0f (1.3x crop applied in EIS, not vertex zoom)
            setZoomImmediate(ACTION_MODE_OUTER_ZOOM)
            
            if (glSurfaceView.renderMode != GLSurfaceView.RENDERMODE_CONTINUOUSLY) {
                glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
            }
        } else if (!enabled && wasEnabled) {
            actionModePendingEnter = false
            val clampedTarget = targetZoomAfterExit.coerceIn(minAllowedZoom, getMaxZoom())
            actionExitTargetZoom = clampedTarget
            if (clampedTarget >= 1.0f) {
                // Exiting to Wide (>= 1.0x): keep displaying Ultra until stWide delivers
                // its first fresh valid frame so preview never freezes or goes blank.
                actionExitPrevWideTs = frameTsNsWide
                actionModePendingExitToWide = true
                if (glSurfaceView.renderMode != GLSurfaceView.RENDERMODE_CONTINUOUSLY) {
                    glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
                }
            } else {
                actionModePendingExitToWide = false
                setZoomImmediate(clampedTarget)
            }
        }

        resetEisComputationCache()
        requestRenderSafely()
    }

    fun setActionModeActive(
        active: Boolean,
        cropScale: Float = actionCropScale,
        targetZoomAfterExit: Float = ACTION_MODE_OUTER_ZOOM
    ) = setActionModeEnabled(active, cropScale, targetZoomAfterExit)

    val isActionModeActive: Boolean get() = isActionModeEnabled
    val isActionModeDisplayActive: Boolean
        get() = (isActionModeEnabled && !actionModePendingEnter) || actionModePendingExitToWide
    val actionCropScaleValue: Float get() = actionCropScale

    val eisWideRsFactorValue: Float get() = wideRsFactor
    val eisUltraRsFactorValue: Float get() = ultraRsFactor

    /** Interpolation delta for debug: latestGyroTs - targetTs (positive = gyro is newer). */
    @Volatile
    private var interpDeltaMs = 0.0f

    // EIS health status (computed once per draw)
    @Volatile
    private var eisStatus: Int = 1
    @Volatile
    private var gyroAgeMs: Long = -1L

    /** Returns a one-line string for on-screen debug overlay. */
    fun getEisDebugOverlay(): String {
        return String.format(
            Locale.US,
            "EIS: shiftX=%.4f shiftY=%.4f roll=%.1f° offW=%.0fms offU=%.0fms Δt=%.1fms hp=%s rollTest=%s",
            debugShiftX, debugShiftY, debugRollDeg,
            rollingShutterOffsetWideNs / 1_000_000.0,
            rollingShutterOffsetUltraNs / 1_000_000.0,
            interpDeltaMs,
            if (eisDebugDisableHighPass) "OFF" else "ON",
            eisRollTestMode.metaValue
        )
    }

    fun getEisStatusOverlay(): String {
        return String.format(Locale.US, "EIS st=%d age=%d n=%d", eisStatus, gyroAgeMs, gyroSampleCount)
    }

    // GyroPath ring buffer (1024 samples, zero-allocation)
    private val gyroTs = LongArray(GYRO_RING_SIZE)
    private val gyroCorr = FloatArray(GYRO_RING_SIZE * 3)  // [pitch, yaw, roll] correction angles
    private val ringFcPitch = FloatArray(GYRO_RING_SIZE)
    private val ringFcYaw = FloatArray(GYRO_RING_SIZE)
    private val ringFcRoll = FloatArray(GYRO_RING_SIZE)
    private var lastLookupFcPitch = 0f
    private var lastLookupFcYaw = 0f
    private var lastLookupFcRoll = 0f
    private val rsDPitchBuf = FloatArray(EIS_ROW_MATRIX_COUNT)
    private val rsDYawBuf = FloatArray(EIS_ROW_MATRIX_COUNT)
    private val rsRowTsBuf = LongArray(EIS_ROW_MATRIX_COUNT)
    private val rsTempRaw = FloatArray(3)
    private val aPitch = FloatArray(GYRO_RING_SIZE)
    private val aYaw = FloatArray(GYRO_RING_SIZE)
    private val aRoll = FloatArray(GYRO_RING_SIZE)
    private val sPitch = FloatArray(GYRO_RING_SIZE)
    private val sYaw = FloatArray(GYRO_RING_SIZE)
    private val sRoll = FloatArray(GYRO_RING_SIZE)
    private val wAbs = FloatArray(GYRO_RING_SIZE)
    private val prevW = FloatArray(GYRO_RING_SIZE * 3)
    private var gyroHead = -1
    private var lastGyroT = 0L
    @Volatile
    private var gyroSampleCount = 0  // tracks how many valid samples have been recorded

    // Low-pass velocity envelope (50 ms) to separate micro-shake from intentional pan/tilt.
    // Updated each gyro sample; used as input to dynamicFc() so back-and-forth 8–12 Hz
    // jitter cancels out, while sustained same-direction motion reads full speed.
    private var velEnvPitch = 0f
    private var velEnvYaw = 0f
    private var velEnvRoll = 0f

    // Video-mode frame timestamps for EIS interpolation (set each frame from SurfaceTexture)
    private var frameTsNsWide = 0L
    private var frameTsNsUltra = 0L
    // Track if we've received at least one valid frame timestamp
    private var hasValidFrameTimestamp = false
    // Track if we've rendered the first frame (to switch back to RENDERMODE_WHEN_DIRTY)
    private var hasRenderedFirstFrame = false
    // Cached latest gyro timestamp for timestamp domain anchoring
    @Volatile
    private var latestGyroTimestampNs = 0L
    
    // Per-stream EIS matrices (computed each frame)
    private val eisMatrixWide = FloatArray(16)
    private val eisMatrixUltra = FloatArray(16)

    // Per-strip EIS matrices for rolling-shutter compensation. Index 0 is the first
    // readout boundary and index EIS_ROW_STRIPS the last; the physical axis (vertical
    // or horizontal on screen) follows sensorOrientation vs displayRotation.
    private val eisRowMatricesWide = Array(EIS_ROW_MATRIX_COUNT) {
        FloatArray(16).also { Matrix.setIdentityM(it, 0) }
    }
    private val eisRowMatricesUltra = Array(EIS_ROW_MATRIX_COUNT) {
        FloatArray(16).also { Matrix.setIdentityM(it, 0) }
    }
    
    // Action Mode EIS: dedicated matrices for recording (preview uses identity)
    private val actionEisMatrixUltra = FloatArray(16)
    private val actionEisRowMatricesUltra = Array(EIS_ROW_MATRIX_COUNT) {
        FloatArray(16).also { Matrix.setIdentityM(it, 0) }
    }
    private val actionEisRowDebugUltra = EisFrameDebug()
    
    private val eisRowIdentity = Array(EIS_ROW_MATRIX_COUNT) {
        FloatArray(16).also { Matrix.setIdentityM(it, 0) }
    }
    private val eisRowDebugWide = EisFrameDebug()
    private val eisRowDebugUltra = EisFrameDebug()
    private val rowCombinedMatrix = FloatArray(16)
    private val rowPointIn = floatArrayOf(0f, 0f, 0f, 1f)
    private val rowPointOut = FloatArray(4)

    // Perspective-correct normal-mode mesh data captured alongside the per-row EIS
    // computation. Kept separate from Action Mode, which still uses the matrix path.
    private class PerspectiveMeshState(rowCount: Int) {
        val yaw = FloatArray(rowCount)
        val pitch = FloatArray(rowCount)
        val legacyTx = FloatArray(rowCount)
        val legacyTy = FloatArray(rowCount)
        var rollRad = 0f
        // Total optical magnification used by the perspective black-edge guard.
        var magnification = 1f
        // Geometry-only magnification baked into mesh vertices (source scaling only; the
        // optical/ISP crop narrows the physical FOV used for gyro rotation projection).
        var meshMagnification = 1f
        // Optical/ISP crop factor of the bound texture (wideIsp on Wide, ultraScale on Ultra).
        var opticalScale = 1f
        var halfFovX = 0f
        var halfFovY = 0f
        var guardScaleK = 1f
        var centerErrNdc = 0f
        var cornerExtraNdc = 0f
        var valid = false
    }

    private val perspWide = PerspectiveMeshState(EIS_ROW_MATRIX_COUNT)
    private val perspUltra = PerspectiveMeshState(EIS_ROW_MATRIX_COUNT)
    private val perspRowRot = FloatArray(EIS_ROW_MATRIX_COUNT * 9)
    private val perspGuardRot = FloatArray(9)
    // 4 corners + 4 edge midpoints of the display area in NDC.
    private val perspGuardPoints = floatArrayOf(
        -1f, -1f, 1f, -1f, -1f, 1f, 1f, 1f,
        -1f, 0f, 1f, 0f, 0f, -1f, 0f, 1f
    )

    // Actual mid-frame gyro lookup offsets used for the latest rendered frame.
    @Volatile
    var lastMidFrameOffsetNsWide: Long = 0L
        private set
    @Volatile
    var lastMidFrameOffsetNsUltra: Long = 0L
        private set

    val lastMidFrameOffsetNs: Long
        get() = if (displayedIsUltra) lastMidFrameOffsetNsUltra else lastMidFrameOffsetNsWide
    
    // Rolling shutter readout time offsets
    private var rollingShutterOffsetWideNs = ROLLING_SHUTTER_OFFSET_WIDE_NS
    private var rollingShutterOffsetUltraNs = ROLLING_SHUTTER_OFFSET_ULTRA_NS

    // Integrated gyro angles (for stabilization)
    private var integratedPitch = 0.0f
    private var integratedYaw = 0.0f
    private var integratedRoll = 0.0f
    private var lastGyroTimestampNs = 0L

    // Stabilized angles for immediate use by onDrawFrame()
    @Volatile
    var stabilizedPitch = 0.0f
    @Volatile
    var stabilizedYaw = 0.0f
    @Volatile
    var stabilizedRoll = 0.0f

    // Debug overlay values
    @Volatile
    private var debugShiftX = 0.0f
    @Volatile
    private var debugShiftY = 0.0f
    @Volatile
    private var debugRollDeg = 0.0f

    // Written on the GL thread, read on the gyro thread for per-lens Limiter v2
    // cutoffs/limits.
    @Volatile
    private var committedIsWide = true

    @Volatile
    var onRequestRender: (() -> Unit)? = null

    @Volatile
    var onZoomSettled: ((settledZoom: Float, generation: Long) -> Unit)? = null

    // Last correction values for frame logging
    private var lastCorr = FloatArray(3) { 0f }

    /** Exact values used to build the EIS matrix for one camera frame. */
    private class EisFrameDebug {
        var targetTsNs = 0L
        var shiftXBeforeClamp = 0f
        var shiftYBeforeClamp = 0f
        var shiftXAfterClamp = 0f
        var shiftYAfterClamp = 0f
        var rollDeg = 0f
        var corrPitch = 0f
        var corrYaw = 0f
        var corrRoll = 0f
        // Limiter v2 outputs (radians) and black-edge guard scale used for this frame.
        var outYaw = 0f
        var outPitch = 0f
        var outRoll = 0f
        var guardScaleK = 1f
        var effectiveFcYaw = 0f
        var effectiveFcPitch = 0f
        var effectiveFcRoll = 0f
        var rsKPitch = 1f
        var rsKYaw = 1f
    }

    private val eisDebugWide = EisFrameDebug()
    private val eisDebugUltra = EisFrameDebug()

    // EIS matrix cache: one computation per unique SurfaceTexture frame.
    private var eisComputedFrameTsWide = Long.MIN_VALUE
    private var eisComputedFrameTsUltra = Long.MIN_VALUE
    private var eisComputedGyroOffsetNs = Long.MIN_VALUE
    private var eisComputedViewWidth = -1
    private var eisComputedViewHeight = -1
    private var eisComputedRollTestMode = RollTestMode.OFF
    private var eisComputedRollSignFlip = false
    private var eisComputedDisableHighPass = false
    private var eisComputedExposureWide = Long.MIN_VALUE
    private var eisComputedSkewWide = Long.MIN_VALUE
    private var eisComputedExposureUltra = Long.MIN_VALUE
    private var eisComputedSkewUltra = Long.MIN_VALUE
    private var eisComputedRsFactorWide = Float.NaN
    private var eisComputedRsFactorUltra = Float.NaN
    private var eisComputedWideOpticalScale = Float.NaN
    private var eisComputedWideVertexZoom = Float.NaN
    private var eisComputedUltraOpticalScale = Float.NaN
    private var eisComputedActionModeEnabled = false
    private var eisComputedActionCropScale = Float.NaN
    private var eisComputedRsV2 = true

    // Getters for debug log metadata
    val isCommittedWide: Boolean
        get() = committedIsWide

    val wideHalfFovX: Float
        get() = if (viewHeight >= viewWidth) WIDE_HALF_FOV_SHORT_RAD else WIDE_HALF_FOV_LONG_RAD

    val wideHalfFovY: Float
        get() = if (viewHeight >= viewWidth) WIDE_HALF_FOV_LONG_RAD else WIDE_HALF_FOV_SHORT_RAD

    val ultraHalfFovX: Float
        get() = if (viewHeight >= viewWidth) ULTRA_HALF_FOV_SHORT_RAD else ULTRA_HALF_FOV_LONG_RAD

    val ultraHalfFovY: Float
        get() = if (viewHeight >= viewWidth) ULTRA_HALF_FOV_LONG_RAD else ULTRA_HALF_FOV_SHORT_RAD

    // Debug log recording
    @Volatile
    private var isLogRecording = false
    private var logRecordStartTimeNs = 0L
    private val logRecordDurationNs = 10_000_000_000L  // 10 seconds
    private val gyroLogEntries = mutableListOf<GyroLogEntry>()
    private val frameLogEntries = mutableListOf<FrameLogEntry>()
    private val frameLogLock = Any()
    private var frameIndex = 0

    // Action Mode Post-Stabilization Recording
    // Records frame timestamps and gyro data for zero-phase post-processing
    @Volatile
    private var isActionModeRecording = false
    private var actionModeRawVideoPath: String? = null
    private val actionModeFrameTimestamps = mutableListOf<Long>()
    private val actionModeGyroSamples = mutableListOf<ActionModeGyroSample>()
    private val actionModeDataLock = Any()
    
    // Callback for MainActivity to handle post-stabilization
    @Volatile
    private var onActionModeRecordingStart: (() -> Unit)? = null
    @Volatile
    private var onActionModeRecordingStop: ((String) -> Unit)? = null  // raw video path

    data class ActionModeGyroSample(
        val sensorTimestampNs: Long,
        val remappedWx: Float,
        val remappedWy: Float,
        val remappedWz: Float
    )

    // CaptureResult timing data, keyed by SENSOR_TIMESTAMP. Results normally arrive
    // after the corresponding SurfaceTexture frame is drawn, so the values are
    // patched into frame log entries at stop time as well as looked up at draw time.
    private class CaptureTimingEntry(
        val lens: Camera2Controller.Lens,
        val sensorTimestampNs: Long,
        val rollingShutterSkewNs: Long,
        val exposureTimeNs: Long,
        val frameDurationNs: Long
    )

    data class CaptureTimingReport(
        val recordedResults: Int,
        val frameCount: Int,
        val exactMatches: Int,
        val nearestMatches: Int
    )

    private val captureTimingLock = Any()
    private val captureTimingEntries = java.util.ArrayDeque<CaptureTimingEntry>()
    private var captureTimingRecordedResults = 0
    @Volatile
    private var isCaptureTimingCollecting = false
    // When EIS is ON, timing must keep flowing outside LOG so the renderer can use
    // the real exposure/skew of each frame instead of the static fallbacks.
    @Volatile
    private var isCaptureTimingAlwaysEnabled = false
    @Volatile
    private var captureTimingReport = CaptureTimingReport(0, 0, 0, 0)

    data class GyroLogEntry(
        val sensorTimestampNs: Long,
        val callbackElapsedRealtimeNs: Long,
        val rawWx: Float,
        val rawWy: Float,
        val rawWz: Float,
        val remappedWx: Float,
        val remappedWy: Float,
        val remappedWz: Float
    )

    data class FrameLogEntry(
        val frameIndex: Int,
        val surfaceTextureTimestampNs: Long,
        val onDrawFrameElapsedRealtimeNs: Long,
        val gyroTimestampUsedNs: Long,
        val integratedYaw: Float,
        val integratedPitch: Float,
        val integratedRoll: Float,
        val highPassYaw: Float,
        val highPassPitch: Float,
        val highPassRoll: Float,
        val shiftXBeforeClamp: Float,
        val shiftYBeforeClamp: Float,
        val shiftXAfterClamp: Float,
        val shiftYAfterClamp: Float,
        val rollDeg: Float,
        val eisMatrix: FloatArray,
        val isUltra: Boolean = false,
        var rollingShutterSkewNs: Long = -1L,
        var exposureTimeNs: Long = -1L,
        var frameDurationNs: Long = -1L,
        var captureTimingMatched: Boolean = false,
        // Limiter v2 fields (appended at end, per spec)
        val limiterV2: Int = 0,
        val outYaw: Float = 0f,
        val outPitch: Float = 0f,
        val outRoll: Float = 0f,
        val guardScaleK: Float = 1f,
        // EIS v2.1 / RS v2 / health fields (appended at end)
        val limiterV21: Int = 1,
        val rsV2: Int = 1,
        val dynamicFc: Int = 1,
        val eisStatus: Int = 0,
        val gyroAgeMs: Long = -1L,
        val gyroSampleCount: Int = 0,
        val effectiveFcYaw: Float = 0f,
        val effectiveFcPitch: Float = 0f,
        val effectiveFcRoll: Float = 0f,
        val rsKPitch: Float = 1f,
        val rsKYaw: Float = 1f,
        val zoom: Float = 1f,
        val perspCenterErrNdc: Float = 0f,
        val perspCornerExtraNdc: Float = 0f
    )

    fun startLogRecording() {
        logRecordStartTimeNs = System.nanoTime()
        gyroLogEntries.clear()
        synchronized(frameLogLock) {
            frameLogEntries.clear()
        }
        frameIndex = 0
        synchronized(captureTimingLock) {
            captureTimingEntries.clear()
            captureTimingRecordedResults = 0
        }
        captureTimingReport = CaptureTimingReport(0, 0, 0, 0)
        // Pre-allocate arrays to avoid allocations during recording
        gyroLogEntries.addAll(List(2500) { GyroLogEntry(0L, 0L, 0f, 0f, 0f, 0f, 0f, 0f) })
        gyroLogEntries.clear()
        frameLogEntries.addAll(List(350) { FrameLogEntry(0, 0L, 0L, 0L, 0f, 0f, 0f, 0f, 0f, 0f, 0f, 0f, 0f, 0f, 0f, FloatArray(16), false, -1L, -1L, -1L, false, 1, 0f, 0f, 0f, 1f, 1, 1, 1, 0, -1L, 0, 0f, 0f, 0f, 1f, 1f, 1f) })
        frameLogEntries.clear()
        isCaptureTimingCollecting = true
        isLogRecording = true
    }

    fun stopLogRecording(): Pair<List<GyroLogEntry>, List<FrameLogEntry>> {
        isLogRecording = false
        // CaptureResults may still be in flight. The list below shares the same
        // FrameLogEntry objects, so finalizeCaptureTiming() patches them in place
        // before writeLogFiles() serializes the CSV.
        val frameSnapshot = synchronized(frameLogLock) {
            frameLogEntries.toList()
        }
        return Pair(gyroLogEntries.toList(), frameSnapshot)
    }

    // Action Mode Post-Stabilization Recording API
    fun setActionModeRecordingCallbacks(
        onStart: (() -> Unit)?,
        onStop: ((String) -> Unit)?
    ) {
        onActionModeRecordingStart = onStart
        onActionModeRecordingStop = onStop
    }

    fun startActionModeRecording(rawVideoPath: String) {
        synchronized(actionModeDataLock) {
            actionModeRawVideoPath = rawVideoPath
            actionModeFrameTimestamps.clear()
            actionModeGyroSamples.clear()
            isActionModeRecording = true
        }
        onActionModeRecordingStart?.invoke()
    }

    fun stopActionModeRecording(): Pair<String, Pair<List<Long>, List<ActionModeGyroSample>>>? {
        val wasRecording = synchronized(actionModeDataLock) {
            val result = isActionModeRecording
            isActionModeRecording = false
            result
        }
        if (!wasRecording) return null
        
        val rawPath = actionModeRawVideoPath ?: return null
        val frameTsSnapshot = synchronized(actionModeDataLock) {
            actionModeFrameTimestamps.toList()
        }
        val gyroSnapshot = synchronized(actionModeDataLock) {
            actionModeGyroSamples.toList()
        }
        actionModeRawVideoPath = null
        onActionModeRecordingStop?.invoke(rawPath)
        return Pair(rawPath, Pair(frameTsSnapshot, gyroSnapshot))
    }

    private fun recordActionModeFrame(frameTimestampNs: Long) {
        if (isActionModeRecording) {
            synchronized(actionModeDataLock) {
                actionModeFrameTimestamps.add(frameTimestampNs)
            }
        }
    }

    private fun recordActionModeGyroSample(sample: ActionModeGyroSample) {
        if (isActionModeRecording) {
            synchronized(actionModeDataLock) {
                actionModeGyroSamples.add(sample)
            }
        }
    }

    /**
     * Gives in-flight CaptureResults a short grace period, patches any remaining
     * frame entries, and stops collecting. Returns final matching statistics.
     */
    fun finalizeCaptureTiming(): CaptureTimingReport {
        synchronized(frameLogLock) {
            patchCaptureTimingsLocked()
        }
        isCaptureTimingCollecting = false
        return captureTimingReport
    }

    val captureTimingStats: CaptureTimingReport
        get() = captureTimingReport

    /**
     * Keeps CaptureResult timing flowing even when no LOG is active, so the EIS
     * renderer always sees the real exposure/skew per frame. Safe to call from any
     * thread. When disabled while not logging, collection stops immediately.
     */
    fun setEisCaptureTimingEnabled(enabled: Boolean) {
        isCaptureTimingAlwaysEnabled = enabled
    }

    /** Called from Camera2Controller's onCaptureCompleted for LOG or always-on EIS timing. */
    fun recordCaptureTiming(
        lens: Camera2Controller.Lens,
        sensorTimestampNs: Long,
        rollingShutterSkewNs: Long,
        exposureTimeNs: Long,
        frameDurationNs: Long
    ) {
        if ((!isCaptureTimingCollecting && !isCaptureTimingAlwaysEnabled) ||
            sensorTimestampNs <= 0L
        ) {
            return
        }
        synchronized(captureTimingLock) {
            captureTimingEntries.addLast(
                CaptureTimingEntry(
                    lens = lens,
                    sensorTimestampNs = sensorTimestampNs,
                    rollingShutterSkewNs = rollingShutterSkewNs,
                    exposureTimeNs = exposureTimeNs,
                    frameDurationNs = frameDurationNs
                )
            )
            captureTimingRecordedResults++
            while (captureTimingEntries.size > CAPTURE_TIMING_RING_SIZE) {
                captureTimingEntries.removeFirst()
            }
        }
    }

    private fun findCaptureTimingLocked(
        lens: Camera2Controller.Lens,
        sensorTimestampNs: Long
    ): CaptureTimingEntry? {
        val iterator = captureTimingEntries.descendingIterator()
        while (iterator.hasNext()) {
            val entry = iterator.next()
            if (entry.lens == lens && entry.sensorTimestampNs == sensorTimestampNs) {
                return entry
            }
        }
        return null
    }

    private fun findNearestCaptureTimingLocked(
        lens: Camera2Controller.Lens,
        sensorTimestampNs: Long,
        toleranceNs: Long
    ): CaptureTimingEntry? {
        var best: CaptureTimingEntry? = null
        var bestDelta = Long.MAX_VALUE
        val iterator = captureTimingEntries.descendingIterator()
        while (iterator.hasNext()) {
            val entry = iterator.next()
            if (entry.lens != lens) continue
            val delta = kotlin.math.abs(entry.sensorTimestampNs - sensorTimestampNs)
            if (delta <= toleranceNs && delta < bestDelta) {
                best = entry
                bestDelta = delta
            }
        }
        return best
    }

    private fun patchCaptureTimingsLocked() {
        var exactMatches = 0
        var nearestMatches = 0
        synchronized(captureTimingLock) {
            for (entry in frameLogEntries) {
                if (entry.captureTimingMatched) {
                    // Filled during draw only via exact timestamp lookup.
                    exactMatches++
                    continue
                }
                val lens = if (entry.isUltra) Camera2Controller.Lens.ULTRAWIDE else Camera2Controller.Lens.WIDE
                val exact = findCaptureTimingLocked(lens, entry.surfaceTextureTimestampNs)
                val timing = exact ?: findNearestCaptureTimingLocked(
                    lens,
                    entry.surfaceTextureTimestampNs,
                    CAPTURE_TIMING_MATCH_TOLERANCE_NS
                )
                if (timing != null) {
                    entry.rollingShutterSkewNs = timing.rollingShutterSkewNs
                    entry.exposureTimeNs = timing.exposureTimeNs
                    entry.frameDurationNs = timing.frameDurationNs
                    entry.captureTimingMatched = true
                    if (exact != null) exactMatches++ else nearestMatches++
                }
            }
            captureTimingReport = CaptureTimingReport(
                recordedResults = captureTimingRecordedResults,
                frameCount = frameLogEntries.size,
                exactMatches = exactMatches,
                nearestMatches = nearestMatches
            )
        }
    }

    @Volatile
    private var isCrossFading: Boolean = false
    private var fadeMix = 0.0f
    // 0.0 = hard-cut / tanpa crossfade; 1.0 = crossfade antar-lensa sedang aktif.
    // Mode Video selalu memaksa nilai ini 0.0.
    @Volatile
    private var fadeAlpha = 0.0f
    private var lensSwitchInitialized = false
    private var lastIsWideActive = true
    @Volatile
    private var lensSwitchProgress = 1.0f
    private var switchingToWide = true
    @Volatile
    private var isPresetJump: Boolean = false
    @Volatile
    private var lastJumpLogDistance: Float = 0.0f
    private var useScalingTransition: Boolean = false

    @Volatile
    private var pendingPhotoCapture: ((ByteBuffer, Int, Int) -> Unit)? = null
    private val captureMvpMatrix = FloatArray(16)
    private val wideOffsetMatrix = FloatArray(16)
    private val wideOffsetBaseMvp = FloatArray(16)
    private val zoomMatrix = FloatArray(16)
    private val finalMvpWide = FloatArray(16)

    @Volatile
    var calibLiveOffsetX: Float = 0.0f
    @Volatile
    var calibLiveOffsetY: Float = -0.015f
    @Volatile
    var calibLiveScale: Float = 1.68f

    private val stMatrixWide = FloatArray(16)
    private val stMatrixUltra = FloatArray(16)
    private val wideAspectMatrix = FloatArray(16)
    private val ultraAspectMatrix = FloatArray(16)
    private val encoderRotateMatrix = FloatArray(16)
    private val finalEncoderMvpMatrix = FloatArray(16)

    // Recording EGL state (used strictly on GLThread)
    private var eglConfig: EGLConfig? = null
    private var encoderInputSurface: Surface? = null
    private var encoderEglSurface: EGLSurface = EGL14.EGL_NO_SURFACE
    @Volatile
    private var isRecording = false
    @Volatile
    private var recordingStartTimeNs = 0L
    @Volatile
    private var encoderVideoWidth = VideoRecorder.VIDEO_WIDTH
    @Volatile
    private var encoderVideoHeight = VideoRecorder.VIDEO_HEIGHT
    @Volatile
    private var targetFps = 30
    @Volatile
    private var recordMinIntervalNs = RECORD_MIN_INTERVAL_30FPS_NS
    @Volatile
    private var recordConstantStepNs = RECORD_STEP_30FPS_NS
    private var lastEncodedRealNs = 0L
    private var nextEncodeTargetNs = 0L
    private var lastVideoPtsNs = -1L

    private val hasPendingWideFrame = AtomicBoolean(false)
    private val hasPendingUltraFrame = AtomicBoolean(false)
    @Volatile
    private var hasReceivedWideFrame = false
    @Volatile
    private var hasReceivedUltraFrame = false

    // Timestamp-matched Hybrid ISP Zoom ring buffers (populated by Camera2 onCaptureStarted/Completed).
    // Confirmed CaptureResult zoom and speculative request.tag zoom are stored in separate rings
    // so a confirmed value always wins and request.tag can never overwrite confirmed data.
    private class IspZoomRing(private val size: Int) {
        val confirmedTs = LongArray(size)
        val confirmedVals = FloatArray(size) { 1.0f }
        var confirmedHead = 0
        val specTs = LongArray(size)
        val specVals = FloatArray(size) { 1.0f }
        var specHead = 0
        var hasConfirmed = false

        fun findConfirmed(ts: Long): Float? {
            for (i in 0 until size) {
                if (confirmedTs[i] == ts) return confirmedVals[i]
            }
            return null
        }

        fun findSpec(ts: Long): Float? {
            for (i in 0 until size) {
                if (specTs[i] == ts) return specVals[i]
            }
            return null
        }

        /** Latest confirmed zoom whose frame timestamp is <= [ts] (never a future frame). */
        fun findLatestConfirmedAtOrBefore(ts: Long): Float? {
            var bestTs = Long.MIN_VALUE
            var bestVal: Float? = null
            for (i in 0 until size) {
                val entryTs = confirmedTs[i]
                if (entryTs > 0L && entryTs <= ts && entryTs > bestTs) {
                    bestTs = entryTs
                    bestVal = confirmedVals[i]
                }
            }
            return bestVal
        }

        fun recordConfirmed(ts: Long, value: Float) {
            hasConfirmed = true
            for (i in 0 until size) {
                if (confirmedTs[i] == ts) {
                    confirmedVals[i] = value
                    return
                }
            }
            confirmedTs[confirmedHead] = ts
            confirmedVals[confirmedHead] = value
            confirmedHead = (confirmedHead + 1) % size
        }

        fun recordSpeculative(ts: Long, value: Float) {
            // Never replace/duplicate a timestamp that already has confirmed data.
            if (findConfirmed(ts) != null) return
            for (i in 0 until size) {
                if (specTs[i] == ts) {
                    specVals[i] = value
                    return
                }
            }
            specTs[specHead] = ts
            specVals[specHead] = value
            specHead = (specHead + 1) % size
        }

        fun reset() {
            confirmedTs.fill(0L)
            confirmedVals.fill(1.0f)
            confirmedHead = 0
            specTs.fill(0L)
            specVals.fill(1.0f)
            specHead = 0
            hasConfirmed = false
        }
    }

    private val ispZoomLock = Any()
    private val wideZoomRing = IspZoomRing(ISP_ZOOM_RING_SIZE)
    private val ultraZoomRing = IspZoomRing(ISP_ZOOM_RING_SIZE)
    @Volatile
    private var currentWideFrameIspZoom = 1.0f
    @Volatile
    private var currentUltraFrameIspZoom = 1.0f
    // Last ISP zoom value confirmed by CaptureResult.CONTROL_ZOOM_RATIO for each lens.
    // Never updated from speculative request.tag data.
    @Volatile
    private var confirmedWideIspZoom = 1.0f
    @Volatile
    private var confirmedUltraIspZoom = 1.0f
    private var currentWideFrameTagZoom = 1.0f
    private var currentUltraFrameTagZoom = 1.0f
    private var currentWideFrameConfirmedZoom: Float? = null
    private var currentUltraFrameConfirmedZoom: Float? = null
    // Confirmed ISP zoom safe for the currently drawn Wide frame (never a future frame's value).
    private var confirmedWideIspForFrame = 1.0f

    // Diagnostics / user-drag state used by throttled zoom logging.
    @Volatile
    private var zoomDragActive: Boolean = false
    @Volatile
    private var isPresetAnimationActive = false
    private var lastZoomDiagLogMs = 0L
    private var lastZoomDiagWideIsp = -1.0f
    private var lastZoomDiagConfirmedWideIsp = -1.0f
    private var lastZoomDiagRenderedZoom = -1.0f

    // ZOOMANIM debug trace state (GL thread only unless noted).
    private var lastAnimUsedWideIsp = -1.0f
    private var lastObservedUsedWideIsp = -1.0f
    private var lastLoggedDisplayedIsUltra: Boolean? = null
    private var lastLoggedLensSwitchProgress = 1.0f

    private val vertexBuffer: FloatBuffer = ByteBuffer
        .allocateDirect(EIS_ROW_MESH_FLOAT_COUNT * FLOAT_SIZE_BYTES)
        .order(ByteOrder.nativeOrder())
        .asFloatBuffer()

    private val transformedVertexBuffer: FloatBuffer = ByteBuffer
        .allocateDirect(EIS_ROW_MESH_FLOAT_COUNT * FLOAT_SIZE_BYTES)
        .order(ByteOrder.nativeOrder())
        .asFloatBuffer()

    private val texCoordBuffer: FloatBuffer = ByteBuffer
        .allocateDirect(EIS_ROW_MESH_FLOAT_COUNT * FLOAT_SIZE_BYTES)
        .order(ByteOrder.nativeOrder())
        .asFloatBuffer()

    init {
        Matrix.setIdentityM(stMatrixWide, 0)
        Matrix.setIdentityM(stMatrixUltra, 0)
        Matrix.setIdentityM(wideAspectMatrix, 0)
        Matrix.setIdentityM(ultraAspectMatrix, 0)
        Matrix.setIdentityM(finalEncoderMvpMatrix, 0)
        // Rotate +90 deg CCW so upright 9:16 portrait image fits 1920x1080 landscape encoder surface
        Matrix.setRotateM(encoderRotateMatrix, 0, 90f, 0f, 0f, 1f)
    }

    fun setUltrawideEnabled(enabled: Boolean) {
        minAllowedZoom = if (enabled) MIN_ZOOM else 1.0f
        if (!enabled && renderedZoom < 1.0f) {
            setZoomImmediate(DEFAULT_ZOOM)
        }
    }

    /** Enable/disable EIS (Gyro-based Electronic Image Stabilization). */
    fun updateEisEnabled(enabled: Boolean) {
        isEisEnabled = enabled
        if (enabled) {
            // Reset integrated angles when enabling
            integratedPitch = 0.0f
            integratedYaw = 0.0f
            integratedRoll = 0.0f
            gyroHead = -1
            gyroSampleCount = 0
            lastGyroTimestampNs = 0L
            latestGyroTimestampNs = 0L
            hasValidFrameTimestamp = false
            frameTsNsWide = 0L
            frameTsNsUltra = 0L
        }
        resetEisComputationCache()
        if (!enabled) {
            // Reset EIS matrices to identity when disabled (removes crop scale)
            Matrix.setIdentityM(eisMatrixWide, 0)
            Matrix.setIdentityM(eisMatrixUltra, 0)
        }
        requestRenderSafely()
    }

    /** Process gyroscope data from MainActivity sensor listener. Called on gyro thread (200 Hz). */
    fun onGyroData(event: SensorEvent) {
        // Always use uncalibrated gyro values with bias compensation
        var rawWx = event.values[0]
        var rawWy = event.values[1]
        var rawWz = event.values[2]
        if (event.values.size >= 6) {
            rawWx -= event.values[3]
            rawWy -= event.values[4]
            rawWz -= event.values[5]
        }

        // Store raw values before remapping for logging
        val rawWxOrig = rawWx
        val rawWyOrig = rawWy
        val rawWzOrig = rawWz

        // Remap gyro axes from sensor frame to display frame based on display rotation.
        // Sensor frame: X=right, Y=up, Z=out of screen (portrait native)
        // Display frame must match the GL view orientation.
        val rot = displayRotation
        if (rot != 0) {
            when (rot) {
                90 -> {   // Display rotated 90° CW from sensor native (landscape right)
                    val tmp = rawWx
                    rawWx = -rawWy
                    rawWy = tmp
                }
                180 -> {  // Display upside-down
                    rawWx = -rawWx
                    rawWy = -rawWy
                }
                270 -> {  // Display rotated 90° CCW from sensor native (landscape left)
                    val tmp = rawWx
                    rawWx = rawWy
                    rawWy = -tmp
                }
            }
        }

        val remappedWx = rawWx
        val remappedWy = rawWy
        val remappedWz = rawWz

        // dt clamp [0.5 ms, 50 ms] to avoid spikes / stalls
        val dt = if (lastGyroTimestampNs > 0) {
            ((event.timestamp - lastGyroTimestampNs) * 1e-9f).coerceIn(0.0005f, 0.05f)
        } else 0.005f
        lastGyroTimestampNs = event.timestamp

        // UNCONDITIONALLY record gyro sample for Action Mode post-stabilization
        // This runs independently of EIS state, photo/calibration mode, or LOG recording.
        // We need full-duration gyro data for post-stabilization filtfilt.
        if (isActionModeRecording) {
            recordActionModeGyroSample(ActionModeGyroSample(
                sensorTimestampNs = event.timestamp,
                remappedWx = remappedWx,
                remappedWy = remappedWy,
                remappedWz = remappedWz
            ))
        }

        // Only process if EIS is effectively active
        if (!isEisEffectivelyEnabled || isCalibrationMode) {
            // Still log if debug CSV recording
            if (isLogRecording) {
                val callbackElapsedRealtimeNs = SystemClock.elapsedRealtimeNanos()
                gyroLogEntries.add(GyroLogEntry(
                    sensorTimestampNs = event.timestamp,
                    callbackElapsedRealtimeNs = callbackElapsedRealtimeNs,
                    rawWx = rawWxOrig,
                    rawWy = rawWyOrig,
                    rawWz = rawWzOrig,
                    remappedWx = remappedWx,
                    remappedWy = remappedWy,
                    remappedWz = remappedWz
                ))
            }
            return
        }

        val nextSlot = (gyroHead + 1) and (GYRO_RING_SIZE - 1)

        // Write gyroTimestamp FIRST, before any volatile head update, so the GL thread
        // never sees a head pointing to a half-written slot.
        gyroTs[nextSlot] = event.timestamp
        latestGyroTimestampNs = event.timestamp

        // Stationary noise deadzone: suppress MEMS micro-noise (< 0.015 rad/s)
        // so a perfectly still phone produces zero gyroCorr output.
        val dx = if (abs(remappedWx) < 0.015f) 0f else remappedWx
        val dy = if (abs(remappedWy) < 0.015f) 0f else remappedWy
        val dz = if (abs(remappedWz) < 0.015f) 0f else remappedWz

        val prev = gyroHead  // OLD head — points to fully written data
        val dtClamped = dt.coerceIn(0.0005f, 0.05f)

        if (prev < 0) {
            // First sample: no previous data to integrate against
            aPitch[nextSlot] = 0f
            aYaw[nextSlot] = 0f
            aRoll[nextSlot] = 0f
            wAbs[nextSlot] = abs(dx) + abs(dy) + abs(dz)
            sPitch[nextSlot] = 0f
            sYaw[nextSlot] = 0f
            sRoll[nextSlot] = 0f
            gyroCorr[nextSlot * 3] = 0f
            gyroCorr[nextSlot * 3 + 1] = 0f
            gyroCorr[nextSlot * 3 + 2] = 0f
            ringFcPitch[nextSlot] = 0f
            ringFcYaw[nextSlot] = 0f
            ringFcRoll[nextSlot] = 0f
            prevW[nextSlot * 3] = dx
            prevW[nextSlot * 3 + 1] = dy
            prevW[nextSlot * 3 + 2] = dz
            stabilizedPitch = 0f
            stabilizedYaw = 0f
            stabilizedRoll = 0f
        } else {
            val prev3 = prev * 3

            // 1) Trapezoidal integration of raw angles (noise-suppressed)
            aPitch[nextSlot] = aPitch[prev] + 0.5f * (dx + prevW[prev3]) * dtClamped
            aYaw[nextSlot]   = aYaw[prev]   + 0.5f * (dy + prevW[prev3 + 1]) * dtClamped
            aRoll[nextSlot]  = aRoll[prev]  + 0.5f * (dz + prevW[prev3 + 2]) * dtClamped

            if (eisDebugDisableHighPass) {
                // Debug: disable high-pass filter, use raw integrated angles directly
                sPitch[nextSlot] = aPitch[nextSlot]
                sYaw[nextSlot] = aYaw[nextSlot]
                sRoll[nextSlot] = aRoll[nextSlot]
                gyroCorr[nextSlot * 3] = 0f
                gyroCorr[nextSlot * 3 + 1] = 0f
                gyroCorr[nextSlot * 3 + 2] = 0f
                ringFcPitch[nextSlot] = 0f
                ringFcYaw[nextSlot] = 0f
                ringFcRoll[nextSlot] = 0f
            } else {
                // 2) Track smoothed angular speed per axis (for adaptive cutoff in Action Mode)
                val totalAbs = abs(dx) + abs(dy) + abs(dz)
                wAbs[nextSlot] = wAbs[prev] + (totalAbs - wAbs[prev]) * (dt * 31f).coerceAtMost(1f)

                // 3) Low-pass filter (path s).
                //    Normal mode: constant fc per axis/lens (no velocity-adaptive boost).
                //    Action Mode: velocity-adaptive fc with 50 ms low-pass envelope.
                val errorHysteresis = EIS_ERROR_HYSTERESIS
                val isWideLens = committedIsWide

                // Action Mode keeps a private constant base fc scale (no UI control).
                val baseFcScale = ACTION_BASE_FC_SCALE

                // Action Mode: dedicated fcMin/fcMax for pitch/yaw (0.16/1.15 Hz) and roll (0.14 Hz)
                // Uses ACTION_DYNAMIC_FC_VELOCITY_THRESHOLD (~25°/s) for velocity-adaptive boost
                val actionModeFcMin = if (isActionModeEnabled) ACTION_FC_MIN_HZ else -1f
                val actionModeFcMax = if (isActionModeEnabled) ACTION_FC_MAX_HZ else -1f
                val actionModeRollFc = if (isActionModeEnabled) ACTION_ROLL_FC_HZ else -1f

                // --- Velocity envelope (50 ms low-pass), Action Mode only ---
                val dtSec = dtClamped
                val alphaEnv = dtSec / (DYNAMIC_FC_ENV_TAU_SEC + dtSec)
                velEnvPitch += alphaEnv * (abs(dx) - velEnvPitch)
                velEnvYaw   += alphaEnv * (abs(dy) - velEnvYaw)
                velEnvRoll  += alphaEnv * (abs(dz) - velEnvRoll)

                fun dynamicFc(fcMinUser: Float, axisEnvVel: Float): Float {
                    // Only called in Action Mode (isActionModeEnabled == true)
                    val effectiveFcMin = if (actionModeFcMin > 0f) actionModeFcMin else fcMinUser
                    val fcMin = effectiveFcMin * baseFcScale
                    val effectiveFcMax = if (actionModeFcMax > 0f) actionModeFcMax else DYNAMIC_FC_MAX_HZ
                    val effectiveThreshold = if (actionModeFcMin > 0f) ACTION_DYNAMIC_FC_VELOCITY_THRESHOLD else DYNAMIC_FC_VELOCITY_THRESHOLD_HIGH
                    val fcMax = max(fcMin, effectiveFcMax * baseFcScale)
                    // Smoothstep interpolation between thresholds
                    val t = ((axisEnvVel - DYNAMIC_FC_VELOCITY_THRESHOLD_LOW) /
                        (effectiveThreshold - DYNAMIC_FC_VELOCITY_THRESHOLD_LOW).toFloat())
                        .coerceIn(0f, 1f)
                    // Smoothstep: 3t² - 2t³
                    val smoothT = t * t * (3f - 2f * t)
                    return fcMin + (fcMax - fcMin) * smoothT
                }

                // Pitch (sensor X -> display vertical)
                val errP = aPitch[nextSlot] - sPitch[prev]
                val fcP: Float = if (isActionModeEnabled) {
                    dynamicFc(if (isWideLens) fcWidePitch else fcUltraPitch, velEnvPitch)
                } else {
                    normalFcPitch(isWideLens)
                }
                val alphaP = 1f - exp(-6.2832f * fcP * dtClamped)
                sPitch[nextSlot] = sPitch[prev] + errP * alphaP

                // Yaw (sensor Y -> display horizontal)
                val errY = aYaw[nextSlot] - sYaw[prev]
                val fcY: Float = if (isActionModeEnabled) {
                    dynamicFc(if (isWideLens) fcWideYaw else fcUltraYaw, velEnvYaw)
                } else {
                    normalFcYaw(isWideLens)
                }
                val alphaY = 1f - exp(-6.2832f * fcY * dtClamped)
                sYaw[nextSlot] = sYaw[prev] + errY * alphaY

                // Roll (sensor Z -> display rotation) - use dedicated Roll fc per lens
                val errR = aRoll[nextSlot] - sRoll[prev]
                val fcR: Float
                val alphaR: Float
                if (isActionModeEnabled) {
                    // Action Mode keeps the exact existing dynamic-fc path.
                    fcR = dynamicFc(actionModeRollFc, velEnvRoll)
                    alphaR = 1f - exp(-6.2832f * fcR * dtClamped)
                } else {
                    // Normal mode: Roll fc is a literal-Hz value. tau = 1 / (2π·fc)
                    // is evaluated in Double so low cutoffs at 60 fps never
                    // underflow/stalls sRoll.
                    fcR = normalFcRoll(isWideLens)
                    val tauSec = 1.0 / (2.0 * Math.PI * fcR.toDouble())
                    val dtSecD = dtClamped.toDouble()
                    alphaR = (dtSecD / (tauSec + dtSecD)).toFloat()
                }
                sRoll[nextSlot] = sRoll[prev] + errR * alphaR

                ringFcPitch[nextSlot] = fcP
                ringFcYaw[nextSlot] = fcY
                ringFcRoll[nextSlot] = fcR

                // Limiter v2.1 (always ON): err = a - s; clamp to ±1.4L; s = a - err;
                // out = soft knee of err (saturates at L). The ring stores out.
                // Normal mode uses the new crop-1.2 angle limits; Action Mode keeps its
                // exact previous LIMITER_V21 limits.
                val lPitch = if (isActionModeEnabled) {
                    if (isWideLens) LIMITER_V21_WIDE_PITCH_L else LIMITER_V21_ULTRA_PITCH_L
                } else {
                    if (isWideLens) LIMITER_V2_WIDE_PITCH_L else LIMITER_V2_ULTRA_PITCH_L
                }
                val lYaw = if (isActionModeEnabled) {
                    if (isWideLens) LIMITER_V21_WIDE_YAW_L else LIMITER_V21_ULTRA_YAW_L
                } else {
                    if (isWideLens) LIMITER_V2_WIDE_YAW_L else LIMITER_V2_ULTRA_YAW_L
                }
                // Normal mode uses the widened per-lens roll headroom; Action Mode
                // keeps LIMITER_V2_ROLL_L exactly as before.
                val lRoll = if (isActionModeEnabled) {
                    LIMITER_V2_ROLL_L
                } else if (isWideLens) {
                    NORMAL_MAX_ROLL_WIDE_RAD
                } else {
                    NORMAL_MAX_ROLL_ULTRA_RAD
                }

                val errP2 = (aPitch[nextSlot] - sPitch[nextSlot])
                    .coerceIn(-1.4f * lPitch, 1.4f * lPitch)
                sPitch[nextSlot] = aPitch[nextSlot] - errP2
                gyroCorr[nextSlot * 3] = softKneeLimiter(errP2, lPitch)

                val errY2 = (aYaw[nextSlot] - sYaw[nextSlot])
                    .coerceIn(-1.4f * lYaw, 1.4f * lYaw)
                sYaw[nextSlot] = aYaw[nextSlot] - errY2
                gyroCorr[nextSlot * 3 + 1] = softKneeLimiter(errY2, lYaw)

                val errR2 = (aRoll[nextSlot] - sRoll[nextSlot])
                    .coerceIn(-1.4f * lRoll, 1.4f * lRoll)
                sRoll[nextSlot] = aRoll[nextSlot] - errR2
                // Action Mode keeps the soft-knee in the ring. Normal mode stores the
                // hard-clamped value here; buildEisMatrixFromPose applies the smooth
                // 80%-to-100% knee exactly once for the final roll correction.
                gyroCorr[nextSlot * 3 + 2] = if (isActionModeEnabled) {
                    softKneeLimiter(errR2, lRoll)
                } else {
                    errR2.coerceIn(-lRoll, lRoll)
                }
            }

            // Update stabilized angles (smooth path)
            stabilizedPitch = sPitch[nextSlot]
            stabilizedYaw = sYaw[nextSlot]
            stabilizedRoll = sRoll[nextSlot]

            prevW[nextSlot * 3] = dx
            prevW[nextSlot * 3 + 1] = dy
            prevW[nextSlot * 3 + 2] = dz
        }

        // FINALLY publish the new head — ALL ring buffer data has been fully written,
        // so the GL thread can never read a half-written slot.
        gyroHead = nextSlot
        // Track sample count (capped at GYRO_RING_SIZE for the ring buffer)
        if (gyroSampleCount < GYRO_RING_SIZE) gyroSampleCount++

        // Log gyro data if recording
        if (isLogRecording) {
            val callbackElapsedRealtimeNs = SystemClock.elapsedRealtimeNanos()
            gyroLogEntries.add(GyroLogEntry(
                sensorTimestampNs = event.timestamp,
                callbackElapsedRealtimeNs = callbackElapsedRealtimeNs,
                rawWx = rawWxOrig,
                rawWy = rawWyOrig,
                rawWz = rawWzOrig,
                remappedWx = remappedWx,
                remappedWy = remappedWy,
                remappedWz = remappedWz
            ))
        }
    }

    private fun requestRenderSafely() {
        try {
            val cb = onRequestRender
            if (cb != null) {
                cb.invoke()
            } else {
                glSurfaceView.requestRender()
            }
        } catch (_: NullPointerException) {
            // GLSurfaceView.setRenderer() has not created GLThread yet
        }
    }

    fun isZoomTransitionActive(): Boolean {
        synchronized(zoomLock) {
            return isAnimating || (!isCalibrationMode && lensSwitchProgress < 1.0f)
        }
    }

    fun getZoomAnimGeneration(): Long = animGeneration.get()

    private fun resetZoomOutHoldLocked(generation: Long) {
        zoomOutHoldGeneration = generation
        zoomOutHoldInitialized = false
        zoomOutHoldActive = false
        zoomOutHoldReleased = true
        zoomOutHoldStartNs = 0L
    }

    private fun logZoomAnim(message: String) {
        if (ENABLE_ZOOM_ANIM_LOG) {
            Log.d(ZOOM_ANIM_LOG_TAG, message)
        }
    }

    private fun fmtZoom(value: Float): String = String.format(Locale.US, "%.3f", value)
    private fun fmtMillis(value: Float): String = String.format(Locale.US, "%.1f", value)

    /** Thread-safe update of the easing curve used by the next zoom animation. */
    fun setZoomEasing(easing: CubicBezierEasing) {
        requestedZoomEasing = easing
    }

    /** Thread-safe update of the preset zoom animation duration in seconds. */
    fun setPresetZoomDurationSec(durationSec: Float) {
        presetZoomDurationSec = durationSec.coerceIn(
            MIN_PRESET_ZOOM_DURATION_SEC,
            MAX_PRESET_ZOOM_DURATION_SEC
        )
    }

    fun setZoomImmediate(zoom: Float) {
        val clamped = zoom.coerceIn(minAllowedZoom, getMaxZoom())
        val logZ = ln(clamped)
        synchronized(zoomLock) {
            val gen = animGeneration.incrementAndGet()
            startLogZoom = logZ
            targetLogZoom = logZ
            renderedLogZoom = logZ
            animElapsed = 0.0f
            animDuration = 0.0f
            isAnimating = false
            lastFrameTimeNs = 0L
            notifiedSettledZoom = false
            resetZoomOutHoldLocked(gen)
            isPresetAnimationActive = false
            presetAnimationGeneration = -1L
            lastSettledGeneration = -1L
        }
        isPresetJump = false
        lastJumpLogDistance = 0.0f
        useScalingTransition = false
        fadeAlpha = 0.0f
        val wideActive = clamped >= 1.0f
        lensSwitchInitialized = true
        lastIsWideActive = wideActive
        lensSwitchProgress = 1.0f
        switchingToWide = wideActive
        isCrossFading = false
        fadeAlpha = 0.0f
        renderedZoom = clamped
        displayedIsUltra = clamped < 1.0f
        requestRenderSafely()
    }

    fun setManualZoom(targetZoom: Float) {
        val clamped = targetZoom.coerceIn(minAllowedZoom, getMaxZoom())
        val targetLog = ln(clamped)
        isPresetJump = false
        lastJumpLogDistance = 0.0f
        val shouldRunContinuous: Boolean
        var cancelLog: String? = null
        synchronized(zoomLock) {
            val wasPreset = isPresetAnimationActive
            val oldGen = animGeneration.get()
            val gen = animGeneration.incrementAndGet()
            if (!isAnimating) {
                lastFrameTimeNs = 0L
            }
            startLogZoom = renderedLogZoom
            targetLogZoom = targetLog
            activeAnimEasing = requestedZoomEasing
            notifiedSettledZoom = false
            isPresetAnimationActive = false
            presetAnimationGeneration = -1L
            lastSettledGeneration = -1L
            resetZoomOutHoldLocked(gen)
            if (wasPreset) {
                cancelLog = "event=cancel gen=$gen reason=manual previousGen=$oldGen zoom=${fmtZoom(exp(renderedLogZoom))}"
            }
            if (abs(targetLogZoom - startLogZoom) < 0.001f) {
                renderedLogZoom = targetLogZoom
                animElapsed = 0.0f
                animDuration = 0.0f
                isAnimating = false
            } else {
                animElapsed = 0.0f
                animDuration = MANUAL_SMOOTH_DURATION_SEC
                isAnimating = true
            }
            shouldRunContinuous = isAnimating || (!isCalibrationMode && lensSwitchProgress < 1.0f)
        }
        cancelLog?.let { logZoomAnim(it) }
        if (shouldRunContinuous && glSurfaceView.renderMode != GLSurfaceView.RENDERMODE_CONTINUOUSLY) {
            glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
        }
        requestRenderSafely()
    }

    fun setManualZoomTarget(zoom: Float) = setManualZoom(zoom)

    /** Lightweight visual zoom update entry point for smooth slider drag. */
    fun setZoomRatio(zoom: Float) = setManualZoom(zoom)

    data class ZoomAnimationStart(
        val generation: Long,
        val durationMs: Long,
        val ignored: Boolean,
        val ignoredReason: String = ""
    )

    /**
     * Starts a preset zoom animation and returns the actual scaled duration in ms so the
     * camera settle fallback can stay safely above it.
     *
     * The DURATION slider is normalized to a full sweep based on mode:
     *   Photo: 0.6x -> 5.0x (FULL_ZOOM_SPAN_PHOTO = 4.4f)
     *   Video: 0.6x -> 10.0x (FULL_ZOOM_SPAN_VIDEO = 9.4f)
     * blended with a 65% base duration so short jumps stay smooth while long jumps remain
     * brisk and responsive.
     */
    fun animateZoomTo(targetZoom: Float): Long {
        return animateZoomToWithInfo(targetZoom).durationMs
    }

    fun animateZoomToWithInfo(
        targetZoom: Float,
        caller: String = "animateZoomTo",
        force: Boolean = false,
        ispTarget: Float = -1f
    ): ZoomAnimationStart {
        val clamped = targetZoom.coerceIn(minAllowedZoom, getMaxZoom())
        val targetLog = ln(clamped)
        val shouldRunContinuous: Boolean
        val scaledDurationMs: Long
        val generation: Long
        val startZoom: Float
        var ignoredReason = "none"
        var ignored = false
        var durMsForLog = 0L
        synchronized(zoomLock) {
            val activeTargetZoom = exp(targetLogZoom)
            if (!force && isPresetAnimationActive && isAnimating &&
                abs(clamped - activeTargetZoom) <= ZOOM_TARGET_ECHO_EPSILON
            ) {
                ignored = true
                ignoredReason = "sameTargetActive"
                generation = animGeneration.get()
                startZoom = exp(renderedLogZoom)
                val remainingMs = ((animDuration - animElapsed).coerceAtLeast(0f) * 1000f).roundToLong()
                durMsForLog = remainingMs
                scaledDurationMs = remainingMs
            } else {
                val oldGen = animGeneration.get()
                val wasPreset = isPresetAnimationActive
                generation = animGeneration.incrementAndGet()
                lastFrameTimeNs = 0L
                startLogZoom = renderedLogZoom
                targetLogZoom = targetLog
                startZoom = exp(startLogZoom)
                // Snapshot once per preset animation so live handle/slider edits cannot change it mid-flight.
                activeAnimEasing = requestedZoomEasing
                val logDist = abs(targetLog - startLogZoom)
                val zoomDelta = abs(clamped - startZoom)
                val frac = (zoomDelta / getFullZoomSpan()).coerceIn(0.0f, 1.0f)
                val scaledDuration = ((0.65f + 0.35f * frac) * presetZoomDurationSec)
                    .coerceIn(MIN_SCALED_PRESET_DURATION_SEC, MAX_SCALED_PRESET_DURATION_SEC)
                activeAnimDurationSec = scaledDuration
                scaledDurationMs = (scaledDuration * 1000f).roundToLong()
                durMsForLog = scaledDurationMs
                val logDelta = logDist
                lastJumpLogDistance = logDelta
                isPresetJump = true
                notifiedSettledZoom = false
                lastSettledGeneration = -1L
                presetAnimationGeneration = generation
                resetZoomOutHoldLocked(generation)
                if (wasPreset && oldGen != generation) {
                    // New target/forced retrigger replaces an active preset animation.
                    ignoredReason = "newTarget"
                }
                if (logDelta < 0.001f) {
                    renderedLogZoom = targetLogZoom
                    // Zero-distance preset still settles once for this generation.
                    animElapsed = activeAnimDurationSec
                    animDuration = 0.0f
                    isAnimating = false
                    isPresetAnimationActive = false
                } else {
                    animElapsed = 0.0f
                    animDuration = activeAnimDurationSec
                    isAnimating = true
                    isPresetAnimationActive = true
                }
            }
            shouldRunContinuous = isAnimating || (!isCalibrationMode && lensSwitchProgress < 1.0f)
        }
        logZoomAnim(
            "event=animate gen=$generation caller=$caller start=${fmtZoom(startZoom)} " +
                "target=${fmtZoom(clamped)} durMs=$durMsForLog ispTarget=${fmtZoom(ispTarget)} " +
                "ignoredReason=$ignoredReason" +
                (if (ignored) " ignored=true" else "")
        )
        if (!ignored) {
            if (shouldRunContinuous && glSurfaceView.renderMode != GLSurfaceView.RENDERMODE_CONTINUOUSLY) {
                glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
            }
            requestRenderSafely()
        }
        return ZoomAnimationStart(generation, scaledDurationMs, ignored, ignoredReason)
    }

    fun setUserDraggingZoom(dragging: Boolean) {
        zoomDragActive = dragging
        if (dragging) {
            var cancelMsg: String? = null
            var shouldRender = false
            synchronized(zoomLock) {
                if (isPresetAnimationActive || isAnimating) {
                    val oldGen = animGeneration.get()
                    val gen = animGeneration.incrementAndGet()
                    cancelMsg = "event=cancel gen=$gen reason=drag previousGen=$oldGen " +
                        "zoom=${fmtZoom(exp(renderedLogZoom))}"
                    isPresetAnimationActive = false
                    isAnimating = false
                    startLogZoom = renderedLogZoom
                    targetLogZoom = renderedLogZoom
                    animElapsed = 0.0f
                    animDuration = 0.0f
                    lastFrameTimeNs = 0L
                    notifiedSettledZoom = false
                    presetAnimationGeneration = -1L
                    lastSettledGeneration = -1L
                    resetZoomOutHoldLocked(gen)
                    shouldRender = true
                }
            }
            cancelMsg?.let { logZoomAnim(it) }
            if (shouldRender) {
                requestRenderSafely()
            }
        }
    }

    fun setPhotoModeEnabled(enabled: Boolean) {
        isPhotoMode = enabled
        if (!enabled) {
            // Switching to Video Mode: allow up to 10x, no immediate clamp needed
        } else {
            // Switching to Photo Mode: clamp current zoom to 5x if it was higher
            val maxPhoto = MAX_PHOTO_ZOOM
            synchronized(zoomLock) {
                val currentLogZ = renderedLogZoom
                val currentZoom = exp(currentLogZ)
                if (currentZoom > maxPhoto) {
                    val clampedLogZ = ln(maxPhoto)
                    renderedLogZoom = clampedLogZ
                    targetLogZoom = clampedLogZ
                    startLogZoom = clampedLogZ
                }
            }
        }
        if (!enabled) {
            // Mode Video: paksa kondisi hard-cut sejak frame berikutnya.
            isCrossFading = false
            fadeAlpha = 0.0f
            lensSwitchProgress = 1.0f
            lastIsWideActive = renderedZoom >= 1.0f
            switchingToWide = lastIsWideActive
            useScalingTransition = false
            fadeMix = if (renderedZoom < 1.0f) 1.0f else 0.0f
        }
        requestRenderSafely()
    }

    fun capturePhotoFrame(callback: (ByteBuffer, Int, Int) -> Unit) {
        pendingPhotoCapture = callback
        requestRenderSafely()
    }

    fun setCalibrationModeEnabled(enabled: Boolean, parallaxCheckMode: Boolean = false) {
        isCalibrationMode = enabled
        isParallaxCheckMode = enabled && parallaxCheckMode
        requestRenderSafely()
    }

    fun recordFrameIspZoom(
        lens: Camera2Controller.Lens,
        sensorTimestampNs: Long,
        zoomRatio: Float,
        confirmed: Boolean
    ) {
        if (sensorTimestampNs <= 0L) return
        val clamped = zoomRatio.coerceAtLeast(1.0f)
        synchronized(ispZoomLock) {
            val ring = if (lens == Camera2Controller.Lens.WIDE) wideZoomRing else ultraZoomRing
            if (confirmed) {
                ring.recordConfirmed(sensorTimestampNs, clamped)
                // Latest confirmed HAL zoom state for this lens.
                if (lens == Camera2Controller.Lens.WIDE) {
                    confirmedWideIspZoom = clamped
                } else {
                    confirmedUltraIspZoom = clamped
                }
            } else {
                ring.recordSpeculative(sensorTimestampNs, clamped)
            }
        }
    }

    private data class FrameIspZoomResolution(
        val usedZoom: Float,
        val confirmedZoom: Float?,
        val tagZoom: Float?,
        val confirmedForFrame: Float
    )

    private fun resolveFrameIspZoom(
        lens: Camera2Controller.Lens,
        sensorTimestampNs: Long,
        lastConfirmedFallback: Float
    ): FrameIspZoomResolution {
        if (sensorTimestampNs <= 0L) {
            return FrameIspZoomResolution(
                lastConfirmedFallback, null, null, lastConfirmedFallback
            )
        }
        synchronized(ispZoomLock) {
            val ring = if (lens == Camera2Controller.Lens.WIDE) wideZoomRing else ultraZoomRing
            val confirmed = ring.findConfirmed(sensorTimestampNs)
            val speculative = ring.findSpec(sensorTimestampNs)
            if (confirmed != null) {
                if (lens == Camera2Controller.Lens.WIDE) {
                    confirmedWideIspZoom = confirmed
                } else {
                    confirmedUltraIspZoom = confirmed
                }
                return FrameIspZoomResolution(
                    usedZoom = confirmed,
                    confirmedZoom = confirmed,
                    tagZoom = speculative ?: confirmed,
                    confirmedForFrame = confirmed
                )
            }
            val confirmedAtOrBefore = ring.findLatestConfirmedAtOrBefore(sensorTimestampNs)
            if (ring.hasConfirmed) {
                // A confirmed value exists for this stream: prefer confirmed state (never newer
                // than this frame) over speculative request.tag, which can run ahead of HAL.
                if (confirmedAtOrBefore != null) {
                    return FrameIspZoomResolution(
                        usedZoom = confirmedAtOrBefore,
                        confirmedZoom = null,
                        tagZoom = speculative,
                        confirmedForFrame = confirmedAtOrBefore
                    )
                }
                if (speculative != null) {
                    // Frames older than the first confirmed result: keep the exact tag instead
                    // of applying a confirmed value that belongs to a future frame.
                    return FrameIspZoomResolution(
                        usedZoom = speculative,
                        confirmedZoom = null,
                        tagZoom = speculative,
                        confirmedForFrame = 1.0f
                    )
                }
                return FrameIspZoomResolution(
                    usedZoom = lastConfirmedFallback,
                    confirmedZoom = null,
                    tagZoom = null,
                    confirmedForFrame = lastConfirmedFallback
                )
            }
            if (speculative != null) {
                // Fallback for devices that never report CaptureResult.CONTROL_ZOOM_RATIO.
                return FrameIspZoomResolution(
                    usedZoom = speculative,
                    confirmedZoom = null,
                    tagZoom = speculative,
                    confirmedForFrame = 1.0f
                )
            }
            return FrameIspZoomResolution(
                usedZoom = lastConfirmedFallback,
                confirmedZoom = null,
                tagZoom = null,
                confirmedForFrame = lastConfirmedFallback
            )
        }
    }

    private fun resetIspZoomHistory() {
        synchronized(ispZoomLock) {
            wideZoomRing.reset()
            ultraZoomRing.reset()
            confirmedWideIspZoom = 1.0f
            confirmedUltraIspZoom = 1.0f
        }
        currentWideFrameIspZoom = 1.0f
        currentUltraFrameIspZoom = 1.0f
        currentWideFrameTagZoom = 1.0f
        currentUltraFrameTagZoom = 1.0f
        currentWideFrameConfirmedZoom = null
        currentUltraFrameConfirmedZoom = null
        confirmedWideIspForFrame = 1.0f
        lastZoomDiagWideIsp = -1.0f
        lastZoomDiagConfirmedWideIsp = -1.0f
        lastZoomDiagRenderedZoom = -1.0f
        lastObservedUsedWideIsp = -1.0f
    }

    private data class ActiveParallax(
        val offsetX: Float,
        val offsetY: Float,
        val scaleRatio: Float,
        val tFocus: Float,
        val clampedDiopter: Float,
        val effectiveNearDiopter: Float
    )

    /**
     * Himpunan rentang fokus [farDiopter, effectiveNear]. Nilai di luar himpunan
     * di-clamp ke batasnya; nilai di dalam diinterpolasi linier ke parameter parallax.
     */
    private fun resolveActiveParallax(
        calibration: ParallaxCalibration,
        diopter: Float
    ): ActiveParallax {
        val effectiveNear = if (calibration.nearDiopter <= calibration.farDiopter) {
            calibration.farDiopter + FOCUS_RANGE_FALLBACK_SPAN
        } else {
            calibration.nearDiopter
        }
        val span = (effectiveNear - calibration.farDiopter).coerceAtLeast(1e-4f)
        val tFocus: Float
        val clampedDiopter: Float
        when {
            diopter <= calibration.farDiopter -> {
                tFocus = 0f
                clampedDiopter = calibration.farDiopter
            }
            diopter >= effectiveNear -> {
                tFocus = 1f
                clampedDiopter = effectiveNear
            }
            else -> {
                tFocus = ((diopter - calibration.farDiopter) / span).coerceIn(0f, 1f)
                clampedDiopter = diopter
            }
        }
        return ActiveParallax(
            offsetX = calibration.farOffsetX +
                (calibration.nearOffsetX - calibration.farOffsetX) * tFocus,
            offsetY = calibration.farOffsetY +
                (calibration.nearOffsetY - calibration.farOffsetY) * tFocus,
            scaleRatio = calibration.farScale +
                (calibration.nearScale - calibration.farScale) * tFocus,
            tFocus = tFocus,
            clampedDiopter = clampedDiopter,
            effectiveNearDiopter = effectiveNear
        )
    }

    /** Snapshot rentang fokus untuk status panel kalibrasi. */
    fun focusRangeState(diopter: Float): FocusRangeState {
        val cal = calibration
        val active = resolveActiveParallax(cal, diopter)
        return FocusRangeState(
            smoothedDiopter = diopter,
            clampedDiopter = active.clampedDiopter,
            farDiopter = cal.farDiopter,
            effectiveNearDiopter = active.effectiveNearDiopter,
            tFocus = active.tFocus
        )
    }

    fun updateCalibrationSliders(offsetX: Float, offsetY: Float, scale: Float) {
        calibLiveOffsetX = offsetX.coerceIn(-0.25f, 0.25f)
        calibLiveOffsetY = offsetY.coerceIn(-0.25f, 0.25f)
        calibLiveScale = scale.coerceIn(1.45f, 1.95f)
        // Mode statis memakai nilai tab aktif ini secara tetap; mode Cek Parallax
        // memakai nilai tFocus dan tetap di-refresh lewat requestRender di bawah.
        requestRenderSafely()
    }

    fun getCurrentEffectiveUltraScale(zoom: Float): Float {
        val active = resolveActiveParallax(calibration, focusDiopters)
        // Both Photo and Video modes use the same normalized progression for ultrawide range
        val uProgress = ((zoom - MIN_ZOOM) / (1.0f - MIN_ZOOM)).coerceIn(0f, 1f)
        return 1.0f + (active.scaleRatio - 1.0f) * uProgress
    }

    fun setFocusDiopters(diopters: Float) {
        val clamped = diopters.coerceIn(0f, 10f)
        // Selalu perbarui target agar perubahan fokus yang bergerak perlahan
        // (langkah < deadband per frame) tidak pernah "beku" di nilai lama.
        hasDiopterTarget = true
        targetDiopter = clamped
        if (abs(smoothedDiopter - clamped) >= DIOPTER_DEADBAND) {
            requestRenderSafely()
        }
    }

    /** Alias untuk Camera2Controller.onWideFocusDistanceChanged → renderer */
    fun updateFocusDiopter(diopters: Float) = setFocusDiopters(diopters)

    fun setStreamSize(size: Size) {
        currentStreamSize = size
        stWide?.setDefaultBufferSize(size.width, size.height)
        stUltra?.setDefaultBufferSize(size.width, size.height)
        glSurfaceView.queueEvent {
            updateAspectMatrices()
        }
    }

    fun setCameraSessionArmed(lens: Camera2Controller.Lens, sensorOrientationDegrees: Int) {
        if (lens == Camera2Controller.Lens.WIDE) {
            wideSensorOrientation = sensorOrientationDegrees
        } else {
            ultraSensorOrientation = sensorOrientationDegrees
        }
        glSurfaceView.queueEvent {
            updateAspectMatrices()
        }
    }

    fun setTargetFps(fps: Int) {
        targetFps = if (fps <= 24) 24 else 30
        if (fps <= 24) {
            recordMinIntervalNs = RECORD_MIN_INTERVAL_24FPS_NS
            recordConstantStepNs = RECORD_STEP_24FPS_NS
        } else {
            recordMinIntervalNs = RECORD_MIN_INTERVAL_30FPS_NS
            recordConstantStepNs = RECORD_STEP_30FPS_NS
        }
    }

    fun startRecording(
        inputSurface: Surface,
        startTimeNs: Long,
        width: Int = currentStreamSize.width,
        height: Int = currentStreamSize.height
    ) {
        glSurfaceView.queueEvent {
            destroyEncoderEglSurface()
            encoderInputSurface = inputSurface
            recordingStartTimeNs = startTimeNs
            encoderVideoWidth = width
            encoderVideoHeight = height
            lastEncodedRealNs = 0L
            nextEncodeTargetNs = 0L
            lastVideoPtsNs = -1L
            isRecording = true
            glSurfaceView.requestRender()
        }
    }

    fun stopRecordingSync() {
        val latch = CountDownLatch(1)
        isRecording = false
        glSurfaceView.queueEvent {
            try {
                destroyEncoderEglSurface()
                encoderInputSurface = null
            } finally {
                latch.countDown()
            }
        }
        try {
            latch.await(1000L, TimeUnit.MILLISECONDS)
        } catch (_: InterruptedException) {
            Thread.currentThread().interrupt()
        }
    }

    fun release() {
        val latch = CountDownLatch(1)
        isRecording = false
        glSurfaceView.queueEvent {
            try {
                destroyEncoderEglSurface()
                encoderInputSurface = null

                surfaceWide?.release()
                surfaceWide = null
                surfaceUltra?.release()
                surfaceUltra = null

                stWide?.setOnFrameAvailableListener(null)
                stWide?.release()
                stWide = null

                stUltra?.setOnFrameAvailableListener(null)
                stUltra?.release()
                stUltra = null

                val textures = intArrayOf(texWide, texUltra).filter { it != 0 }.toIntArray()
                if (textures.isNotEmpty()) {
                    GLES20.glDeleteTextures(textures.size, textures, 0)
                }
                texWide = 0
                texUltra = 0

                if (programId != 0) {
                    GLES20.glDeleteProgram(programId)
                    programId = 0
                }
            } finally {
                latch.countDown()
            }
        }
        try {
            latch.await(600L, TimeUnit.MILLISECONDS)
        } catch (_: InterruptedException) {
            Thread.currentThread().interrupt()
        }
    }

    override fun onSurfaceCreated(gl: GL10?, config: KhronosEglConfig?) {
        GLES20.glClearColor(0.0f, 0.0f, 0.0f, 1.0f)

        eglConfig = resolveRecordableEglConfig()

        programId = createProgram(VERTEX_SHADER, FRAGMENT_SHADER)
        aPositionHandle = GLES20.glGetAttribLocation(programId, "aPosition")
        aSourcePosHandle = GLES20.glGetAttribLocation(programId, "aSourcePos")
        aTexCoordHandle = GLES20.glGetAttribLocation(programId, "aTexCoord")
        uMvpMatrixHandle = GLES20.glGetUniformLocation(programId, "uMvpMatrix")
        uWideTexMatrixHandle = GLES20.glGetUniformLocation(programId, "uWideTexMatrix")
        uUltraTexMatrixHandle = GLES20.glGetUniformLocation(programId, "uUltraTexMatrix")
        uWideTexHandle = GLES20.glGetUniformLocation(programId, "uWideTex")
        uUltraTexHandle = GLES20.glGetUniformLocation(programId, "uUltraTex")
        uRenderModeHandle = GLES20.glGetUniformLocation(programId, "uRenderMode")
        uUltraScaleHandle = GLES20.glGetUniformLocation(programId, "uUltraScale")
        uUltraOffsetHandle = GLES20.glGetUniformLocation(programId, "uUltraOffset")
        uWideAlphaHandle = GLES20.glGetUniformLocation(programId, "uWideAlpha")
        uEdgeFeatherHandle = GLES20.glGetUniformLocation(programId, "uEdgeFeather")

        surfaceWide?.release()
        surfaceUltra?.release()
        stWide?.setOnFrameAvailableListener(null)
        stWide?.release()
        stUltra?.setOnFrameAvailableListener(null)
        stUltra?.release()

        hasPendingWideFrame.set(false)
        hasPendingUltraFrame.set(false)
        hasReceivedWideFrame = false
        hasReceivedUltraFrame = false
        frameTsNsWide = 0L
        frameTsNsUltra = 0L
        hasValidFrameTimestamp = false
        lastFrameTimeNs = 0L
        lensSwitchInitialized = false
        lensSwitchProgress = 1.0f
        resetEisComputationCache()
        resetIspZoomHistory()

        texWide = createExternalOesTexture()
        texUltra = createExternalOesTexture()

        val size = currentStreamSize
        val wideTexture = SurfaceTexture(texWide).apply {
            setDefaultBufferSize(size.width, size.height)
            setOnFrameAvailableListener {
                hasPendingWideFrame.set(true)
                if (!displayedIsUltra || isCrossFading || isAnimating ||
                    lensSwitchProgress < 1.0f || isCalibrationMode || !hasReceivedWideFrame ||
                    actionModePendingExitToWide
                ) {
                    requestRenderSafely()
                }
            }
        }
        stWide = wideTexture

        val ultraTexture = SurfaceTexture(texUltra).apply {
            setDefaultBufferSize(size.width, size.height)
            setOnFrameAvailableListener {
                hasPendingUltraFrame.set(true)
                if (displayedIsUltra || isCrossFading || isAnimating ||
                    lensSwitchProgress < 1.0f || isCalibrationMode || !hasReceivedUltraFrame ||
                    actionModePendingEnter
                ) {
                    requestRenderSafely()
                }
            }
        }
        stUltra = ultraTexture

        val sWide = Surface(wideTexture)
        val sUltra = Surface(ultraTexture)
        surfaceWide = sWide
        surfaceUltra = sUltra

        // Ensure continuous rendering starts immediately on GL thread to consume camera frames
        glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
        glSurfaceView.requestRender()

        glSurfaceView.post {
            onSurfacesReady(sWide, sUltra)
        }
    }

    override fun onSurfaceChanged(gl: GL10?, width: Int, height: Int) {
        viewWidth = width
        viewHeight = height
        GLES20.glViewport(0, 0, width, height)
        updateAspectMatrices()
    }

    override fun onDrawFrame(gl: GL10?) {
        // Always drain BOTH dual-stream SurfaceTextures on every frame so neither BufferQueue stalls
        var wideUpdated = false
        if (hasPendingWideFrame.getAndSet(false)) {
            try {
                stWide?.updateTexImage()
                stWide?.getTransformMatrix(stMatrixWide)
                val ts = stWide?.timestamp ?: 0L
                // Use this frame's timestamp for EIS interpolation (Wide stream)
                if (ts > 0L) {
                    frameTsNsWide = ts
                    hasValidFrameTimestamp = true
                }
                val wideIspRes = resolveFrameIspZoom(
                    Camera2Controller.Lens.WIDE,
                    ts,
                    confirmedWideIspZoom
                )
                // Never override the drawn frame's true confirmed CONTROL_ZOOM_RATIO
                // downward: those pixels are physically cropped by this ratio, and
                // substituting a smaller value would apply GL zoom on top of an already
                // cropped frame (the 2.8x double-zoom jump). Any stray cropped frame
                // arriving mid-flight is handled strictly against its real ratio via
                // wideScale = (renderedZoom / wideIsp).coerceAtLeast(1.0f).
                val usedWideIsp = wideIspRes.usedZoom.coerceAtLeast(1.0f)
                val confirmedWideForFrame = wideIspRes.confirmedForFrame
                if (confirmedWideForFrame > 1.02f) {
                    val isActiveAnim: Boolean
                    val isHeld: Boolean
                    synchronized(zoomLock) {
                        isActiveAnim = isAnimating || isPresetAnimationActive
                        isHeld = zoomOutHoldActive && !zoomOutHoldReleased
                    }
                    if (isActiveAnim && !isHeld && renderedZoom < confirmedWideForFrame - 0.02f) {
                        logZoomAnim(
                            "event=strayCroppedFrame gen=${animGeneration.get()} " +
                                "confirmed=${fmtZoom(confirmedWideForFrame)} " +
                                "used=${fmtZoom(usedWideIsp)} renderedZoom=${fmtZoom(renderedZoom)} ts=$ts"
                        )
                    }
                }
                currentWideFrameIspZoom = usedWideIsp
                currentWideFrameTagZoom = wideIspRes.tagZoom ?: usedWideIsp
                currentWideFrameConfirmedZoom = wideIspRes.confirmedZoom
                confirmedWideIspForFrame = confirmedWideForFrame
                hasReceivedWideFrame = true
                wideUpdated = true
            } catch (e: Exception) {
                Log.w(TAG, "stWide updateTexImage failed", e)
            }
        }

        var ultraUpdated = false
        if (hasPendingUltraFrame.getAndSet(false)) {
            try {
                stUltra?.updateTexImage()
                stUltra?.getTransformMatrix(stMatrixUltra)
                val ts = stUltra?.timestamp ?: 0L
                // Use ultra frame timestamp for EIS interpolation (Ultra stream)
                if (ts > 0L) {
                    frameTsNsUltra = ts
                    hasValidFrameTimestamp = true
                }
                val ultraIspRes = resolveFrameIspZoom(
                    Camera2Controller.Lens.ULTRAWIDE,
                    ts,
                    confirmedUltraIspZoom
                )
                currentUltraFrameIspZoom = ultraIspRes.usedZoom
                currentUltraFrameTagZoom = ultraIspRes.tagZoom ?: ultraIspRes.usedZoom
                currentUltraFrameConfirmedZoom = ultraIspRes.confirmedZoom
                hasReceivedUltraFrame = true
                ultraUpdated = true
            } catch (e: Exception) {
                Log.w(TAG, "stUltra updateTexImage failed", e)
            }
        }

        // Resolve Action Mode enter/exit frame-ready handoffs before computing zoom & EIS.
        var forceUiZoomNotify = false
        if (isActionModeEnabled && actionModePendingEnter) {
            if (ultraUpdated && frameTsNsUltra > 0L && frameTsNsUltra != actionEnterPrevUltraTs) {
                actionModePendingEnter = false
                synchronized(zoomLock) {
                    val gen = animGeneration.incrementAndGet()
                    renderedLogZoom = 0.0f
                    targetLogZoom = 0.0f
                    startLogZoom = 0.0f
                    animElapsed = 0.0f
                    animDuration = 0.0f
                    isAnimating = false
                    isPresetAnimationActive = false
                    presetAnimationGeneration = -1L
                    lastSettledGeneration = -1L
                    resetZoomOutHoldLocked(gen)
                }
                renderedZoom = 1.0f
                displayedIsUltra = true
                committedIsWide = false
                resetEisComputationCache()
                forceUiZoomNotify = true
                val readyCb = onActionModeUltraReady
                if (readyCb != null) {
                    glSurfaceView.post { readyCb.invoke() }
                }
            }
        } else if (!isActionModeEnabled && actionModePendingExitToWide) {
            if (wideUpdated && frameTsNsWide > 0L && frameTsNsWide != actionExitPrevWideTs) {
                actionModePendingExitToWide = false
                val targetZ = actionExitTargetZoom.coerceIn(minAllowedZoom, getMaxZoom())
                val targetLogZ = ln(targetZ)
                synchronized(zoomLock) {
                    val gen = animGeneration.incrementAndGet()
                    startLogZoom = targetLogZ
                    targetLogZoom = targetLogZ
                    renderedLogZoom = targetLogZ
                    animElapsed = 0.0f
                    animDuration = 0.0f
                    isAnimating = false
                    isPresetAnimationActive = false
                    notifiedSettledZoom = false
                    presetAnimationGeneration = -1L
                    lastSettledGeneration = -1L
                    resetZoomOutHoldLocked(gen)
                }
                renderedZoom = targetZ
                displayedIsUltra = targetZ < 1.0f
                committedIsWide = targetZ >= 1.0f
                resetEisComputationCache()
                forceUiZoomNotify = true
            }
        }

        // Effective Action Mode display state:
        // - During pending enter: keep showing Wide if available until stUltra delivers a fresh valid frame.
        // - During pending exit to Wide: keep showing Ultra until stWide delivers a fresh valid frame.
        val useActionModeRenderPath = when {
            isActionModeEnabled && !actionModePendingEnter -> true
            isActionModeEnabled && actionModePendingEnter -> !hasReceivedWideFrame
            !isActionModeEnabled && actionModePendingExitToWide -> true
            else -> false
        }

        val nowNs = System.nanoTime()
        // Hold zoom-out animation at the current Wide ISP crop until a confirmed full-FOV
        // Wide frame (confirmedWideIsp <= 1.02f) arrives, with a short safety timeout.
        val zoomOutHoldFloor = maxOf(1.0f, confirmedWideIspForFrame)
        val zoomOutHoldAllowed = !isPhotoMode && !isCalibrationMode &&
            !isActionModeEnabled && !useActionModeRenderPath
        val zoomUpdate = stepLogZoomAnimation(nowNs, zoomOutHoldFloor, zoomOutHoldAllowed)
        var zoom = zoomUpdate.zoom

        // Lock resting zoom within 0.005f of 1.0x or 0.6x cleanly when animation is finished
        if (!zoomUpdate.stillMoving) {
            if (abs(zoom - 1.0f) <= 0.005f) {
                zoom = 1.0f
                synchronized(zoomLock) {
                    renderedLogZoom = 0.0f
                    targetLogZoom = 0.0f
                }
            } else if (abs(zoom - MIN_ZOOM.toFloat()) <= 0.005f) {
                zoom = MIN_ZOOM.toFloat()
                synchronized(zoomLock) {
                    renderedLogZoom = LOG_MIN_ZOOM.toFloat()
                    targetLogZoom = LOG_MIN_ZOOM.toFloat()
                }
            }
        }
        renderedZoom = if (useActionModeRenderPath) 1.0f else zoom
        displayedIsUltra = if (useActionModeRenderPath) true else (zoom < 1.0f)
        // Sync lens focal gain for EIS
        committedIsWide = !displayedIsUltra

        // Smooth VCM focus diopter in time-domain so mid-range focus steps never jitter parallax
        if (hasDiopterTarget) {
            if (!hasSmoothedDiopter) {
                hasSmoothedDiopter = true
                smoothedDiopter = targetDiopter
            } else {
                val diopterAlpha = 1.0f - exp(-zoomUpdate.dtSec / DIOPTER_EMA_TAU_SEC)
                val diffDiopter = targetDiopter - smoothedDiopter
                if (abs(diffDiopter) < DIOPTER_DEADBAND) {
                    smoothedDiopter = targetDiopter
                } else {
                    smoothedDiopter += diffDiopter * diopterAlpha
                    if (zoom <= 1.05f || isCrossFading || isCalibrationMode) {
                        requestRenderSafely()
                    }
                }
            }
            focusDiopters = smoothedDiopter
        }

        val wideScale: Float
        val wideOffsetX: Float
        val wideOffsetY: Float
        val ultraScale: Float
        val ultraOffsetX: Float
        val ultraOffsetY: Float
        val ultraMix: Float
        val activeAspectMatrix: FloatArray
        var scaleWideDuringCrossfade = false

        val wideIsp = currentWideFrameIspZoom.coerceAtLeast(1.0f)
        val ultraIsp = currentUltraFrameIspZoom.coerceAtLeast(1.0f)

        if (isCalibrationMode) {
            isCrossFading = false
            fadeAlpha = 0.0f
            lensSwitchInitialized = false
            lensSwitchProgress = 1.0f
            useScalingTransition = false
            wideScale = (1.0f / wideIsp).coerceAtLeast(0.5f)
            wideOffsetX = 0.0f
            wideOffsetY = 0.0f

            // Kalibrasi statis: nilai tab aktif dipakai tetap (tidak berubah karena fokus).
            // Cek Parallax: koreksi mengikuti tFocus di dalam himpunan [farDiopter, effectiveNear].
            val active = resolveActiveParallax(calibration, focusDiopters)
            val desiredCalibOffsetX = if (isParallaxCheckMode) active.offsetX else calibLiveOffsetX
            val desiredCalibOffsetY = if (isParallaxCheckMode) active.offsetY else calibLiveOffsetY
            val desiredCalibScale = if (isParallaxCheckMode) active.scaleRatio else calibLiveScale
            val desiredCalibUltra = desiredCalibScale.coerceAtLeast(1.0f)
            val maxSafeShift = (desiredCalibUltra - 1.0f).coerceAtLeast(0f).toFloat()
            ultraOffsetX = desiredCalibOffsetX.coerceIn(-maxSafeShift, maxSafeShift)
            ultraOffsetY = desiredCalibOffsetY.coerceIn(-maxSafeShift, maxSafeShift)
            ultraScale = (desiredCalibUltra / ultraIsp).coerceAtLeast(1.0f)
            ultraMix = when {
                hasReceivedWideFrame && hasReceivedUltraFrame -> 0.5f
                hasReceivedUltraFrame -> 1.0f
                else -> 0.0f
            }
            activeAspectMatrix = wideAspectMatrix
        } else if (isPhotoMode) {
            // ============================================================
            // MODE FOTO: crossfade + scaling aktif di KEDUA arah (in/out)
            // ============================================================
            
            // Action Mode override: always use Ultrawide (shouldn't happen as Action Mode forces video mode)
            if (useActionModeRenderPath) {
                lensSwitchInitialized = true
                lastIsWideActive = false
                lensSwitchProgress = 1.0f
                switchingToWide = false
                useScalingTransition = false
                fadeAlpha = 0.0f
                isCrossFading = false
                fadeMix = 1.0f
                ultraMix = 1.0f
                
                val active = resolveActiveParallax(calibration, focusDiopters)
                val uProgress = 1.0f
                val ultraScaleRatio = 1.0f + (active.scaleRatio - 1.0f) * uProgress
                val desiredUltraTotalScale = ultraScaleRatio.coerceAtLeast(1.0f)
                val maxSafeShift = (desiredUltraTotalScale - 1.0f).coerceAtLeast(0f)
                
                wideScale = 1.0f
                wideOffsetX = 0.0f
                wideOffsetY = 0.0f
                ultraScale = (desiredUltraTotalScale / ultraIsp).coerceAtLeast(1.0f)
                ultraOffsetX = active.offsetX.coerceIn(-maxSafeShift, maxSafeShift)
                ultraOffsetY = active.offsetY.coerceIn(-maxSafeShift, maxSafeShift)
                activeAspectMatrix = ultraAspectMatrix
            } else {
                val isWideActive = zoom >= 1.0f

                // Pre-trigger scaling+crossfade hanya untuk lompatan preset yang
                // benar-benar jauh (> 0.65 log-distance). Perpindahan mepet atau
                // geseran pelan memulai crossfade tepat di batas 1.0x agar scaling
                // Wide tidak membeku di bawah 1.0x.
                val farPresetJump = isPresetJump &&
                    lastJumpLogDistance > PHOTO_FAR_JUMP_LOG_THRESHOLD
                val zoomingInToWide = farPresetJump &&
                    !lastIsWideActive &&
                    zoomUpdate.targetZoom >= 0.999f &&
                    zoom >= LENS_SWITCH_IN_LEAD_ZOOM
                val desiredWideActive = isWideActive || zoomingInToWide

                if (!hasReceivedWideFrame || !hasReceivedUltraFrame) {
                    lensSwitchInitialized = true
                    lastIsWideActive = isWideActive
                    lensSwitchProgress = 1.0f
                    switchingToWide = isWideActive
                    useScalingTransition = false
                    fadeMix = if (isWideActive) 0.0f else 1.0f
                    isCrossFading = false
                    fadeAlpha = 0.0f
                } else {
                if (!lensSwitchInitialized) {
                    lensSwitchInitialized = true
                    lastIsWideActive = isWideActive
                    lensSwitchProgress = 1.0f
                    switchingToWide = isWideActive
                    useScalingTransition = false
                    fadeAlpha = 0.0f
                } else if (desiredWideActive != lastIsWideActive) {
                    // Trigger atau reverse crossfade – aktif untuk ZOOM-IN dan ZOOM-OUT.
                    lensSwitchProgress = if (lensSwitchProgress < 1.0f) {
                        (1.0f - lensSwitchProgress).coerceIn(0.0f, 1.0f)
                    } else {
                        0.0f
                    }
                    switchingToWide = desiredWideActive
                    lastIsWideActive = desiredWideActive
                    useScalingTransition = true
                    if (glSurfaceView.renderMode != GLSurfaceView.RENDERMODE_CONTINUOUSLY) {
                        glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
                    }
                }

                if (lensSwitchProgress < 1.0f) {
                    lensSwitchProgress = (lensSwitchProgress + zoomUpdate.dtSec / LENS_SWITCH_FADE_SEC)
                        .coerceAtMost(1.0f)

                    // Jangan selesaikan crossfade zoom-in selagi renderedZoom
                    // masih < 1.0x. Tahan di 0.999 agar Wide terus ikut
                    // mengecil/membesar bersama zoom, bukan membeku di 1.0.
                    if (switchingToWide && zoom < 1.0f) {
                        lensSwitchProgress = lensSwitchProgress.coerceAtMost(0.999f)
                    }

                    val sFade = lensSwitchProgress * lensSwitchProgress *
                        (3.0f - 2.0f * lensSwitchProgress)
                    val wideAlpha = if (switchingToWide) sFade else (1.0f - sFade)
                    fadeMix = (1.0f - wideAlpha).coerceIn(0.0f, 1.0f)
                    isCrossFading = lensSwitchProgress < 1.0f
                    fadeAlpha = if (isCrossFading) 1.0f else 0.0f
                } else {
                    fadeMix = if (lastIsWideActive) 0.0f else 1.0f
                    isCrossFading = false
                    fadeAlpha = 0.0f
                    useScalingTransition = false
                }
            }

            ultraMix = fadeMix
            scaleWideDuringCrossfade = fadeAlpha > 0.5f && useScalingTransition
            val desiredWideTotalScale: Float
            val desiredUltraTotalScale: Float

            // Skala/offset Ultra aktif saat zoom < 1.0 atau saat crossfade.
            if (zoom < 1.0f || ultraMix > 0.001f || scaleWideDuringCrossfade) {
                val active = resolveActiveParallax(calibration, focusDiopters)
                val activeOffsetX = active.offsetX
                val activeOffsetY = active.offsetY
                val activeScaleRatio = active.scaleRatio

                // 0.60x = sensor ultrawide utuh; 1.00x = menyatu dengan Wide.
                val uZoom = ((zoom - MIN_ZOOM) / (1.0f - MIN_ZOOM)).coerceIn(0f, 1f)
                val ultraGlobal = if (zoom > 1.0f) zoom else 1.0f
                desiredUltraTotalScale = ultraGlobal *
                    (1.0f + (activeScaleRatio - 1.0f) * uZoom)

                val maxSafeShift = (desiredUltraTotalScale - 1.0f).coerceAtLeast(0f)
                ultraOffsetX = (activeOffsetX * uZoom).coerceIn(-maxSafeShift, maxSafeShift)
                ultraOffsetY = (activeOffsetY * uZoom).coerceIn(-maxSafeShift, maxSafeShift)

                // Wide mengikuti renderedZoom penuh selama crossfade (bisa < 1.0
                // sehingga terlihat mengecil/membesar di atas texUltra).
                desiredWideTotalScale = if (scaleWideDuringCrossfade) {
                    zoom
                } else {
                    zoom.coerceAtLeast(1.0f)
                }

                if (scaleWideDuringCrossfade && zoom < 1.05f) {
                    wideOffsetX = ultraOffsetX - (activeOffsetX * zoom)
                    wideOffsetY = ultraOffsetY - (activeOffsetY * zoom)
                } else {
                    wideOffsetX = 0.0f
                    wideOffsetY = 0.0f
                }
            } else {
                desiredWideTotalScale = zoom
                wideOffsetX = 0.0f
                wideOffsetY = 0.0f
                desiredUltraTotalScale = 1.0f
                ultraOffsetX = 0.0f
                ultraOffsetY = 0.0f
            }

            wideScale = if (scaleWideDuringCrossfade) {
                // Tanpa floor: Wide boleh < 1.0 selama crossfade agar scaling terlihat.
                desiredWideTotalScale / wideIsp
            } else {
                (desiredWideTotalScale / wideIsp).coerceAtLeast(1.0f)
            }
            ultraScale = (desiredUltraTotalScale / ultraIsp).coerceAtLeast(1.0f)
            activeAspectMatrix = if (ultraMix >= 0.99f) ultraAspectMatrix else wideAspectMatrix
            }
        } else {
            // ============================================================
            // MODE VIDEO: Unified S-curve log-zoom animation (same as Photo),
            // but lens crossing at 1.0x is a hard-cut (no crossfade, no PiP scaling).
            // ============================================================
            
            // Action Mode override: always use Ultrawide with actionCropScale in EIS
            if (useActionModeRenderPath) {
                // Force Ultrawide rendering with 1.0x display zoom (crop in EIS)
                lensSwitchInitialized = true
                lastIsWideActive = false
                lensSwitchProgress = 1.0f
                switchingToWide = false
                useScalingTransition = false
                fadeAlpha = 0.0f
                isCrossFading = false
                fadeMix = 1.0f
                ultraMix = 1.0f
                
                val active = resolveActiveParallax(calibration, focusDiopters)
                // In Action Mode, we use 1.0x as base zoom, ACTION_MODE_CROP_SCALE (1.3x) applied in EIS
                // Preview shows static 1.3x crop (via effectiveUltraScale in drawUnifiedQuad)
                // Encoder uses full sensor (ultraScale=1.0) with Action Mode EIS matrices
                val uProgress = 1.0f  // Full calibrated parallax at 1.0x
                val ultraScaleRatio = 1.0f + (active.scaleRatio - 1.0f) * uProgress
                val desiredUltraTotalScale = ultraScaleRatio.coerceAtLeast(1.0f)
                val maxSafeShift = (desiredUltraTotalScale - 1.0f).coerceAtLeast(0f)
                
                wideScale = 1.0f
                wideOffsetX = 0.0f
                wideOffsetY = 0.0f
                // ultraScale = 1.0 for encoder (full sensor), preview overrides to 1.3 in drawUnifiedQuad
                ultraScale = 1.0f
                ultraOffsetX = active.offsetX.coerceIn(-maxSafeShift, maxSafeShift)
                ultraOffsetY = active.offsetY.coerceIn(-maxSafeShift, maxSafeShift)
                activeAspectMatrix = ultraAspectMatrix
            } else {
                val isWideActive = zoom >= 1.0f
                // Force all lens-transition state to "completed" every frame so
                // there is never a crossfade or wide-frame scaling overlay in Video.
                lensSwitchInitialized = true
                lastIsWideActive = isWideActive
                lensSwitchProgress = 1.0f
                switchingToWide = isWideActive
                useScalingTransition = false
                fadeAlpha = 0.0f
                isCrossFading = false
                fadeMix = if (isWideActive) 0.0f else 1.0f
                ultraMix = fadeMix

                if (isWideActive) {
                    // Wide lens active (zoom >= 1.0f): render ONLY texWide
                    // at exact renderedZoom scale. Never shrink wide below 1.0f.
                    wideScale = (zoom / wideIsp).coerceAtLeast(1.0f)
                    wideOffsetX = 0.0f
                    wideOffsetY = 0.0f
                    ultraScale = 1.0f
                    ultraOffsetX = 0.0f
                    ultraOffsetY = 0.0f
                } else {
                    // Ultra lens active (zoom < 1.0f): render ONLY texUltra
                    // with normalized progression across [0.60, 1.00) so 0.60x = native FOV.
                    val active = resolveActiveParallax(calibration, focusDiopters)
                    // Normalized progression across ultrawide zoom range [0.60, 1.00)
                    val uProgress = ((zoom - MIN_ZOOM) / (1.0f - MIN_ZOOM)).coerceIn(0f, 1f)
                    // At 0.60x: uProgress=0 -> ultraScale=1.0f (native), offsets=0f
                    // At 1.00x: uProgress=1 -> full calibrated parallax params
                    val ultraScaleRatio = 1.0f + (active.scaleRatio - 1.0f) * uProgress
                    val desiredUltraTotalScale = ultraScaleRatio.coerceAtLeast(1.0f)
                    val maxSafeShift = (desiredUltraTotalScale - 1.0f).coerceAtLeast(0f)
                    wideScale = 1.0f
                    wideOffsetX = 0.0f
                    wideOffsetY = 0.0f
                    ultraScale = (desiredUltraTotalScale / ultraIsp).coerceAtLeast(1.0f)
                    ultraOffsetX = (active.offsetX * uProgress).coerceIn(-maxSafeShift, maxSafeShift)
                    ultraOffsetY = (active.offsetY * uProgress).coerceIn(-maxSafeShift, maxSafeShift)
                }
                activeAspectMatrix = if (isWideActive) wideAspectMatrix else ultraAspectMatrix
            }
        }

        // ZOOMANIM trace: log Wide ISP step changes while a zoom transition is active.
        val animationActiveForLog = zoomUpdate.stillMoving || isAnimating ||
            isPresetAnimationActive || zoomDragActive
        if (animationActiveForLog && lastObservedUsedWideIsp > 0f &&
            abs(wideIsp - lastObservedUsedWideIsp) > 0.001f
        ) {
            logZoomAnim(
                "event=usedWideIspChange gen=${animGeneration.get()} " +
                    "from=${fmtZoom(lastObservedUsedWideIsp)} to=${fmtZoom(wideIsp)} " +
                    "confirmedWideIsp=${fmtZoom(confirmedWideIspForFrame)} " +
                    "renderedZoom=${fmtZoom(renderedZoom)} isPresetAnim=$isPresetAnimationActive"
            )
        }
        lastObservedUsedWideIsp = wideIsp

        // ZOOMANIM trace: log lens-switch fade start/end (Photo crossfade) and hard lens cuts.
        val previousLensSwitchProgress = lastLoggedLensSwitchProgress
        if (isPhotoMode && !isCalibrationMode && lensSwitchProgress < 1.0f &&
            previousLensSwitchProgress >= 1.0f
        ) {
            logZoomAnim(
                "event=lensSwitchStart gen=${animGeneration.get()} " +
                    "toWide=$switchingToWide zoom=${fmtZoom(renderedZoom)}"
            )
        } else if (isPhotoMode && !isCalibrationMode && lensSwitchProgress >= 1.0f &&
            previousLensSwitchProgress < 1.0f
        ) {
            logZoomAnim(
                "event=lensSwitchEnd gen=${animGeneration.get()} " +
                    "toWide=$switchingToWide zoom=${fmtZoom(renderedZoom)}"
            )
        }
        lastLoggedLensSwitchProgress = lensSwitchProgress
        val lastUltraLogged = lastLoggedDisplayedIsUltra
        if (lastUltraLogged != null && lastUltraLogged != displayedIsUltra) {
            val toLens = if (displayedIsUltra) "ULTRA" else "WIDE"
            val gen = animGeneration.get()
            logZoomAnim(
                "event=lensSwitchStart gen=$gen to=$toLens mode=cut " +
                    "zoom=${fmtZoom(renderedZoom)}"
            )
            logZoomAnim(
                "event=lensSwitchEnd gen=$gen to=$toLens mode=cut " +
                    "zoom=${fmtZoom(renderedZoom)}"
            )
        }
        lastLoggedDisplayedIsUltra = displayedIsUltra

        // Throttled zoom diagnostics: logged while animating/dragging or when ISP zoom changes.
        val activeTagZoom = if (displayedIsUltra) currentUltraFrameTagZoom else currentWideFrameTagZoom
        val activeConfirmedZoom =
            if (displayedIsUltra) currentUltraFrameConfirmedZoom else currentWideFrameConfirmedZoom
        val activeFrameTs = if (displayedIsUltra) frameTsNsUltra else frameTsNsWide
        val effectiveTotalZoom = if (displayedIsUltra) {
            ultraIsp * ultraScale
        } else {
            wideIsp * wideScale
        }
        val diagNowMs = SystemClock.elapsedRealtime()
        val wideIspChangedDiag = abs(wideIsp - lastZoomDiagWideIsp) > 0.001f ||
            abs(confirmedWideIspForFrame - lastZoomDiagConfirmedWideIsp) > 0.001f
        val zoomDiagActive = zoomUpdate.stillMoving || isAnimating || zoomDragActive ||
            isPresetAnimationActive || wideIspChangedDiag ||
            abs(zoom - lastZoomDiagRenderedZoom) > 0.0005f
        if (zoomDiagActive &&
            (wideIspChangedDiag || diagNowMs - lastZoomDiagLogMs >= ZOOM_DIAG_INTERVAL_MS)
        ) {
            lastZoomDiagLogMs = diagNowMs
            lastZoomDiagWideIsp = wideIsp
            lastZoomDiagConfirmedWideIsp = confirmedWideIspForFrame
            lastZoomDiagRenderedZoom = zoom
            Log.d(
                TAG,
                "ZOOMDIAG lens=${if (displayedIsUltra) "ULTRA" else "WIDE"}" +
                    " ts=$activeFrameTs" +
                    " tagZoom=$activeTagZoom" +
                    " confirmedZoom=${activeConfirmedZoom ?: -1f}" +
                    " confirmedWideIsp=$confirmedWideIspForFrame" +
                    " usedWideIsp=$wideIsp" +
                    " renderedZoom=$renderedZoom" +
                    " wideScale=$wideScale" +
                    " ultraScale=$ultraScale" +
                    " effectiveTotalZoom=$effectiveTotalZoom" +
                    " isPresetAnim=$isPresetAnimationActive" +
                    " isDragging=$zoomDragActive" +
                    " isPhotoMode=$isPhotoMode" +
                    " scaleWideDuringCrossfade=$scaleWideDuringCrossfade"
            )
        }

        // Compute per-stream EIS matrices AFTER zoom/ISP/scale are resolved so EIS stays
        // 1:1 optically stabilized across the full zoom range (0.6x..5.0x, including > 2.5x).
        if (isEisEnabled && !isCalibrationMode && !isPhotoMode && hasValidFrameTimestamp) {
            val timingWide = synchronized(captureTimingLock) {
                if (frameTsNsWide > 0L) {
                    findCaptureTimingLocked(Camera2Controller.Lens.WIDE, frameTsNsWide)
                } else {
                    null
                }
            }
            val timingUltra = synchronized(captureTimingLock) {
                if (frameTsNsUltra > 0L) {
                    findCaptureTimingLocked(Camera2Controller.Lens.ULTRAWIDE, frameTsNsUltra)
                } else {
                    null
                }
            }
            val exposureWide = timingWide?.exposureTimeNs?.takeIf { it > 0L }
                ?: EIS_EXPOSURE_FALLBACK_NS
            val skewWide = timingWide?.rollingShutterSkewNs?.takeIf { it > 0L }
                ?: ROLLING_SHUTTER_FALLBACK_WIDE_NS
            val exposureUltra = timingUltra?.exposureTimeNs?.takeIf { it > 0L }
                ?: EIS_EXPOSURE_FALLBACK_NS
            val skewUltra = timingUltra?.rollingShutterSkewNs?.takeIf { it > 0L }
                ?: ROLLING_SHUTTER_FALLBACK_ULTRA_NS

            val wideVertexZoom = wideScale.coerceAtLeast(1.0f)
            val ultraOpticalScale = (ultraScale * ultraIsp).coerceAtLeast(1.0f)
            val actionRenderActive = useActionModeRenderPath

            val inputsChanged =
                gyroOffsetNs != eisComputedGyroOffsetNs ||
                    viewWidth != eisComputedViewWidth ||
                    viewHeight != eisComputedViewHeight ||
                    eisRollTestMode != eisComputedRollTestMode ||
                    eisRollSignFlip != eisComputedRollSignFlip ||
                    eisDebugDisableHighPass != eisComputedDisableHighPass ||
                    actionRenderActive != eisComputedActionModeEnabled ||
                    actionCropScale != eisComputedActionCropScale ||
                    rsV2Enabled != eisComputedRsV2

            if (frameTsNsWide > 0L && (
                inputsChanged ||
                    frameTsNsWide != eisComputedFrameTsWide ||
                    exposureWide != eisComputedExposureWide ||
                    skewWide != eisComputedSkewWide ||
                    wideRsFactor != eisComputedRsFactorWide ||
                    abs(wideIsp - eisComputedWideOpticalScale) > 1e-4f ||
                    abs(wideVertexZoom - eisComputedWideVertexZoom) > 1e-4f
                )
            ) {
                lastMidFrameOffsetNsWide = computeEisForStream(
                    eisMatrixWide,
                    eisRowMatricesWide,
                    frameTsNsWide,
                    exposureWide,
                    skewWide,
                    true,  // isWide
                    wideIsp,
                    wideVertexZoom,
                    wideVertexZoom,  // digitalZoom = wideVertexZoom
                    eisDebugWide,
                    eisRowDebugWide
                )
                eisComputedFrameTsWide = frameTsNsWide
                eisComputedExposureWide = exposureWide
                eisComputedSkewWide = skewWide
                eisComputedRsFactorWide = wideRsFactor
                eisComputedWideOpticalScale = wideIsp
                eisComputedWideVertexZoom = wideVertexZoom
            }
            if (frameTsNsUltra > 0L && (
                inputsChanged ||
                    frameTsNsUltra != eisComputedFrameTsUltra ||
                    exposureUltra != eisComputedExposureUltra ||
                    skewUltra != eisComputedSkewUltra ||
                    ultraRsFactor != eisComputedRsFactorUltra ||
                    abs(ultraOpticalScale - eisComputedUltraOpticalScale) > 1e-4f
                )
            ) {
                // digitalZoom for Ultra: ultraScale in normal mode; max(ultraScale, actionCropScale) in Action Mode
                val ultraDigitalZoom = if (isActionModeEnabled || actionModePendingExitToWide) {
                    max(ultraScale, actionCropScale)
                } else {
                    ultraScale
                }
                lastMidFrameOffsetNsUltra = computeEisForStream(
                    eisMatrixUltra,
                    eisRowMatricesUltra,
                    frameTsNsUltra,
                    exposureUltra,
                    skewUltra,
                    false,  // isUltra
                    ultraOpticalScale,
                    1.0f,
                    ultraDigitalZoom,  // digitalZoom for RS damping
                    eisDebugUltra,
                    eisRowDebugUltra
                )
                eisComputedFrameTsUltra = frameTsNsUltra
                eisComputedExposureUltra = exposureUltra
                eisComputedSkewUltra = skewUltra
                eisComputedRsFactorUltra = ultraRsFactor
                eisComputedUltraOpticalScale = ultraOpticalScale
            }

            // Action Mode EIS: dedicated heavy-damping matrices for recording only
            // Computed when Action Mode is active and we're recording (or about to record)
            if (isActionModeEnabled && frameTsNsUltra > 0L && (
                inputsChanged ||
                    frameTsNsUltra != eisComputedFrameTsUltra ||
                    exposureUltra != eisComputedExposureUltra ||
                    skewUltra != eisComputedSkewUltra ||
                    ultraRsFactor != eisComputedRsFactorUltra ||
                    abs(ultraOpticalScale - eisComputedUltraOpticalScale) > 1e-4f
                )
            ) {
                computeActionModeEis(
                    frameTsNsUltra,
                    exposureUltra,
                    skewUltra,
                    ultraOpticalScale,
                    ultraScale
                )
            }

            eisComputedGyroOffsetNs = gyroOffsetNs
            eisComputedViewWidth = viewWidth
            eisComputedViewHeight = viewHeight
            eisComputedRollTestMode = eisRollTestMode
            eisComputedRollSignFlip = eisRollSignFlip
            eisComputedDisableHighPass = eisDebugDisableHighPass
            eisComputedActionModeEnabled = actionRenderActive
            eisComputedActionCropScale = actionCropScale
            eisComputedRsV2 = rsV2Enabled
        }

        // Overlay reads the exact values used for the currently displayed stream.
        if (isEisEnabled && !isCalibrationMode && !isPhotoMode) {
            val activeEisDebug = if (displayedIsUltra) eisDebugUltra else eisDebugWide
            debugShiftX = activeEisDebug.shiftXAfterClamp
            debugShiftY = activeEisDebug.shiftYAfterClamp
            debugRollDeg = activeEisDebug.rollDeg
        } else {
            debugShiftX = 0.0f
            debugShiftY = 0.0f
            debugRollDeg = 0.0f
        }

        // EIS health status (computed once per draw)
        val nowElapsedNs = SystemClock.elapsedRealtimeNanos()
        val latestGyroTs = latestGyroTimestampNs
        gyroAgeMs = if (latestGyroTs > 0L) {
            ((nowElapsedNs - latestGyroTs) / 1_000_000L).coerceAtLeast(0L)
        } else {
            -1L
        }
        val activeFrameTsNs = if (displayedIsUltra) frameTsNsUltra else frameTsNsWide
        val activeEisDebugForStatus = if (displayedIsUltra) eisDebugUltra else eisDebugWide
        val activeEisMatrixForStatus = if (displayedIsUltra) eisMatrixUltra else eisMatrixWide
        eisStatus = when {
            !isEisEffectivelyEnabled -> 1
            isPhotoMode || isCalibrationMode -> 4
            !hasValidFrameTimestamp || activeFrameTsNs <= 0L -> 2
            gyroSampleCount < 2 || latestGyroTs <= 0L -> 3
            activeEisDebugForStatus.targetTsNs > latestGyroTs + 20_000_000L -> 5
            isMatrixIdentity(activeEisMatrixForStatus) -> 6
            else -> 0
        }

        // Notify UI at most every 50ms while moving, and trigger settled callbacks only when BOTH zoom & lens fade finish
        val reportedZoom = renderedZoom
        // Use the generation captured inside stepLogZoomAnimation under zoomLock; never re-read
        // the live animGeneration field here (a new animation may have started during drawing).
        val reportGeneration = zoomUpdate.generation
        val zoomChanged = abs(reportedZoom - lastReportedZoom) >= 0.0005f
        val crossedBoundary = (lastReportedZoom < 1.0f) != (reportedZoom < 1.0f) ||
            (lastReportedZoom < 0.85f) != (reportedZoom < 0.85f)
        val stillTransitioning = zoomUpdate.stillMoving || (!isCalibrationMode && lensSwitchProgress < 1.0f)
        if (stillTransitioning) {
            notifiedSettledZoom = false
        }
        // Preset settlement is atomic with zoomLock state: only emit for the generation that
        // genuinely completed its full preset animation, was not held, and has not settled yet.
        val settledGenerationNow: Long = if (!stillTransitioning && zoomUpdate.settledGeneration > 0L) {
            synchronized(zoomLock) {
                val gen = zoomUpdate.settledGeneration
                if (animGeneration.get() == gen &&
                    presetAnimationGeneration == gen &&
                    !isAnimating &&
                    !isPresetAnimationActive &&
                    !(zoomOutHoldActive && !zoomOutHoldReleased) &&
                    animElapsed >= activeAnimDurationSec &&
                    lastSettledGeneration < gen
                ) {
                    lastSettledGeneration = gen
                    gen
                } else {
                    -1L
                }
            }
        } else {
            -1L
        }
        val settledNow = settledGenerationNow > 0L
        if (forceUiZoomNotify ||
            crossedBoundary ||
            (zoomChanged && (nowNs - lastReportedZoomNs >= UI_ZOOM_NOTIFY_INTERVAL_NS)) ||
            settledNow
        ) {
            lastReportedZoomNs = nowNs
            lastReportedZoom = reportedZoom
            if (settledNow) {
                notifiedSettledZoom = true
                logZoomAnim(
                    "event=settled gen=$settledGenerationNow reason=renderer zoom=${fmtZoom(reportedZoom)}"
                )
            }
            glSurfaceView.post {
                // Drop stale posts from an older animation generation.
                if (reportGeneration < animGeneration.get()) {
                    logZoomAnim(
                        "event=staleUiPost gen=$reportGeneration latest=${animGeneration.get()} " +
                            "settled=$settledNow"
                    )
                    return@post
                }
                onRenderedZoomChanged(reportedZoom, reportGeneration)
                if (settledNow) {
                    onZoomSettled?.invoke(reportedZoom, settledGenerationNow)
                }
            }
        }

        val previewReady = when {
            isCalibrationMode -> hasReceivedWideFrame || hasReceivedUltraFrame
            ultraMix >= 0.99f -> hasReceivedUltraFrame
            ultraMix <= 0.01f -> hasReceivedWideFrame
            else -> hasReceivedWideFrame && hasReceivedUltraFrame
        }
        if (!previewReady) {
            GLES20.glViewport(0, 0, viewWidth, viewHeight)
            GLES20.glClear(GLES20.GL_COLOR_BUFFER_BIT)
            if (isAnimating || lensSwitchProgress < 1.0f) {
                requestRenderSafely()
            }
            return
        }

        val photoCallback = pendingPhotoCapture
        if (photoCallback != null) {
            pendingPhotoCapture = null
            val capW = minOf(currentStreamSize.width, currentStreamSize.height).coerceAtLeast(1)
            val capH = max(currentStreamSize.width, currentStreamSize.height).coerceAtLeast(1)
            captureOffscreenFrame(
                width = capW,
                height = capH,
                wideScale = wideScale,
                wideOffsetX = wideOffsetX,
                wideOffsetY = wideOffsetY,
                ultraScale = ultraScale,
                ultraOffsetX = ultraOffsetX,
                ultraOffsetY = ultraOffsetY,
                ultraMix = ultraMix,
                callback = photoCallback
            )
        }

        // Encode BEFORE preview draw so Adreno GMEM renders encoder first, then leaves preview bound for eglSwapBuffers
        val activeSourceUpdated = if (displayedIsUltra) ultraUpdated else wideUpdated
        if (isRecording && !isCalibrationMode && (activeSourceUpdated || zoomUpdate.stillMoving)) {
            val stepNs = recordConstantStepNs
            val shouldEncode = if (lastEncodedRealNs == 0L) {
                nextEncodeTargetNs = nowNs + stepNs
                true
            } else if (targetFps <= 24) {
                val toleranceNs = 9_000_000L
                val minGuardNs = 31_000_000L
                if (nowNs >= nextEncodeTargetNs - toleranceNs && (nowNs - lastEncodedRealNs) >= minGuardNs) {
                    nextEncodeTargetNs = max(nextEncodeTargetNs + stepNs, nowNs - toleranceNs)
                    true
                } else {
                    false
                }
            } else {
                (nowNs - lastEncodedRealNs) >= recordMinIntervalNs
            }

            if (shouldEncode) {
                lastEncodedRealNs = nowNs
                // Capture the exact frame timestamp being encoded
                val encodedFrameTsNs = frameTsNsUltra
                drawToEncoderSurface(
                    nowNs = nowNs,
                    wideScale = wideScale,
                    wideOffsetX = wideOffsetX,
                    wideOffsetY = wideOffsetY,
                    ultraScale = ultraScale,
                    ultraOffsetX = ultraOffsetX,
                    ultraOffsetY = ultraOffsetY,
                    ultraMix = ultraMix
                )
                // Record frame timestamp for Action Mode post-stabilization
                // using the exact frame timestamp that was just encoded
                if (isActionModeEnabled && isActionModeRecording && encodedFrameTsNs > 0L) {
                    recordActionModeFrame(encodedFrameTsNs)
                }
            }
        }

        GLES20.glViewport(0, 0, viewWidth, viewHeight)
        GLES20.glClear(GLES20.GL_COLOR_BUFFER_BIT)

        drawUnifiedQuad(
            mvpMatrix = activeAspectMatrix,
            wideScale = wideScale,
            wideOffsetX = wideOffsetX,
            wideOffsetY = wideOffsetY,
            ultraScale = ultraScale,
            ultraOffsetX = ultraOffsetX,
            ultraOffsetY = ultraOffsetY,
            ultraMix = ultraMix
        )

        // Switch back to RENDERMODE_WHEN_DIRTY after first frame to save power
        if (!hasRenderedFirstFrame) {
            hasRenderedFirstFrame = true
            if (glSurfaceView.renderMode == GLSurfaceView.RENDERMODE_CONTINUOUSLY) {
                glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_WHEN_DIRTY
            }
        }

        // Log frame data if recording. These are the exact values used for the
        // displayed stream's eisMatrix, including the actual gyro lookup timestamp.
        if (isLogRecording) {
            val eisDebug = if (displayedIsUltra) eisDebugUltra else eisDebugWide
            val lens = if (displayedIsUltra) Camera2Controller.Lens.ULTRAWIDE else Camera2Controller.Lens.WIDE
            val frameTsNs = if (displayedIsUltra) frameTsNsUltra else frameTsNsWide
            val perspState = if (displayedIsUltra) perspUltra else perspWide
            val usePerspLog = isEisEffectivelyEnabled && !isActionModeEnabled &&
                !actionModePendingExitToWide && !isCalibrationMode &&
                rsV2Enabled && perspState.valid
            val guardScaleKLog = if (usePerspLog) perspState.guardScaleK else eisDebug.guardScaleK
            val perspCenterErrLog = if (usePerspLog) perspState.centerErrNdc else 0f
            val perspCornerExtraLog = if (usePerspLog) perspState.cornerExtraNdc else 0f
            val timing = synchronized(captureTimingLock) {
                findCaptureTimingLocked(lens, frameTsNs)
            }
            synchronized(frameLogLock) {
                frameLogEntries.add(FrameLogEntry(
                    frameIndex = frameIndex++,
                    surfaceTextureTimestampNs = frameTsNs,
                    onDrawFrameElapsedRealtimeNs = SystemClock.elapsedRealtimeNanos(),
                    gyroTimestampUsedNs = eisDebug.targetTsNs,
                    integratedYaw = aYaw[gyroHead],
                    integratedPitch = aPitch[gyroHead],
                    integratedRoll = aRoll[gyroHead],
                    highPassYaw = eisDebug.corrYaw,
                    highPassPitch = eisDebug.corrPitch,
                    highPassRoll = eisDebug.corrRoll,
                    shiftXBeforeClamp = eisDebug.shiftXBeforeClamp,
                    shiftYBeforeClamp = eisDebug.shiftYBeforeClamp,
                    shiftXAfterClamp = eisDebug.shiftXAfterClamp,
                    shiftYAfterClamp = eisDebug.shiftYAfterClamp,
                    rollDeg = eisDebug.rollDeg,
                    eisMatrix = (if (displayedIsUltra) eisMatrixUltra else eisMatrixWide).copyOf(),
                    isUltra = displayedIsUltra,
                    rollingShutterSkewNs = timing?.rollingShutterSkewNs ?: -1L,
                    exposureTimeNs = timing?.exposureTimeNs ?: -1L,
                    frameDurationNs = timing?.frameDurationNs ?: -1L,
                    captureTimingMatched = timing != null,
                    // Limiter v2 fields (always 1 since Limiter v2 is the only path)
                    limiterV2 = 1,
                    outYaw = eisDebug.outYaw,
                    outPitch = eisDebug.outPitch,
                    outRoll = eisDebug.outRoll,
                    guardScaleK = guardScaleKLog,
                    // EIS v2.1 / RS v2 / health fields
                    limiterV21 = 1,
                    rsV2 = rsV2Flag,
                    dynamicFc = 0,
                    eisStatus = this.eisStatus,
                    gyroAgeMs = this.gyroAgeMs,
                    gyroSampleCount = this.gyroSampleCount,
                    effectiveFcYaw = eisDebug.effectiveFcYaw,
                    effectiveFcPitch = eisDebug.effectiveFcPitch,
                    effectiveFcRoll = eisDebug.effectiveFcRoll,
                    rsKPitch = eisDebug.rsKPitch,
                    rsKYaw = eisDebug.rsKYaw,
                    zoom = renderedZoom,
                    perspCenterErrNdc = perspCenterErrLog,
                    perspCornerExtraNdc = perspCornerExtraLog
                ))
            }
        }

        // Switch back to RENDERMODE_WHEN_DIRTY after first frame to save power
        if (!hasRenderedFirstFrame) {
            hasRenderedFirstFrame = true
            if (glSurfaceView.renderMode == GLSurfaceView.RENDERMODE_CONTINUOUSLY) {
                glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_WHEN_DIRTY
            }
        }

        // Manual/non-preset zoom transitions no longer emit the preset `settled` event,
        // so return to power-saving WHEN_DIRTY once all motion has truly finished.
        if (!isAnimating && !isPresetAnimationActive && !zoomDragActive &&
            lensSwitchProgress >= 1.0f &&
            !actionModePendingEnter && !actionModePendingExitToWide &&
            glSurfaceView.renderMode == GLSurfaceView.RENDERMODE_CONTINUOUSLY
        ) {
            glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_WHEN_DIRTY
        }

        if ((isAnimating || lensSwitchProgress < 1.0f) &&
            glSurfaceView.renderMode == GLSurfaceView.RENDERMODE_WHEN_DIRTY
        ) {
            requestRenderSafely()
        }
    }

    private data class ZoomStepResult(
        val zoom: Float,
        val logZoom: Float,
        val targetZoom: Float,
        val stillMoving: Boolean,
        val dtSec: Float,
        val heldByIspZoom: Boolean = false,
        // Generation snapshot captured under zoomLock during this step. Never re-read
        // animGeneration outside the lock for settle/UI callbacks belonging to this frame.
        val generation: Long = -1L,
        // Non-negative only when this frame legitimately completed a preset animation
        // (for this generation), is not held, reached its full duration, and has not
        // already been settled. Finalized to lastSettledGeneration once callbacks emit.
        val settledGeneration: Long = -1L
    )

    private fun stepLogZoomAnimation(
        nowNs: Long,
        zoomOutHoldFloor: Float,
        allowIspZoomOutHold: Boolean
    ): ZoomStepResult {
        synchronized(zoomLock) {
            val rawDtNs = if (lastFrameTimeNs == 0L) 0L else (nowNs - lastFrameTimeNs).coerceAtLeast(0L)
            val rawDtMs = rawDtNs / 1_000_000f
            val dt = if (lastFrameTimeNs == 0L) {
                0.016f
            } else {
                (rawDtNs / 1_000_000_000f).coerceIn(0.002f, 0.050f)
            }
            lastFrameTimeNs = nowNs
            val generation = animGeneration.get()
            if (rawDtMs > 45f && (isAnimating || isPresetAnimationActive)) {
                logZoomAnim(
                    "event=hitch gen=$generation dtRawMs=${fmtMillis(rawDtMs)} " +
                        "dtClampedMs=${fmtMillis(dt * 1000f)} " +
                        "elapsedMs=${fmtMillis(animElapsed * 1000f)} " +
                        "durMs=${fmtMillis(animDuration * 1000f)} " +
                        "held=${zoomOutHoldActive && !zoomOutHoldReleased} " +
                        "isPresetAnim=$isPresetAnimationActive"
                )
            }

            val targetZoom = exp(targetLogZoom)
            if (!isAnimating) {
                zoomOutHoldActive = false
                zoomOutHoldReleased = true
                zoomOutHoldInitialized = false
                zoomOutHoldStartNs = 0L
                val completedPreset = presetAnimationGeneration == generation &&
                    !isPresetAnimationActive &&
                    animElapsed >= activeAnimDurationSec &&
                    lastSettledGeneration < generation
                return ZoomStepResult(
                    exp(renderedLogZoom),
                    renderedLogZoom,
                    targetZoom,
                    false,
                    dt,
                    generation = generation,
                    settledGeneration = if (completedPreset) generation else -1L
                )
            }

            // Strict one-way pre-start hold latch: decide only once for this generation,
            // and only while no motion has started yet (animElapsed == 0). Once released,
            // later/intermediate confirmed ISP results can never pause or rewind the animation.
            if (!zoomOutHoldInitialized || zoomOutHoldGeneration != generation) {
                zoomOutHoldGeneration = generation
                zoomOutHoldInitialized = true
                zoomOutHoldStartNs = 0L
                val zoomingOut = targetLogZoom < startLogZoom - 1e-4f
                val shouldHold = allowIspZoomOutHold && isPresetAnimationActive &&
                    animElapsed <= 0.0f && zoomingOut && zoomOutHoldFloor > 1.02f
                zoomOutHoldActive = shouldHold
                zoomOutHoldReleased = !shouldHold
                if (shouldHold) {
                    zoomOutHoldStartNs = nowNs
                    logZoomAnim(
                        "event=holdStart gen=$generation reason=ispCropped waitedMs=0 " +
                            "confirmedWideIsp=${fmtZoom(zoomOutHoldFloor)} " +
                            "usedWideIsp=${fmtZoom(currentWideFrameIspZoom)}"
                    )
                }
            }

            if (zoomOutHoldActive && !zoomOutHoldReleased) {
                val waitedNs = (nowNs - zoomOutHoldStartNs).coerceAtLeast(0L)
                val waitedMs = waitedNs / 1_000_000L
                val confirmedNow = zoomOutHoldFloor
                when {
                    confirmedNow <= 1.02f -> {
                        zoomOutHoldActive = false
                        zoomOutHoldReleased = true
                        logZoomAnim(
                            "event=holdRelease gen=$generation reason=confirmed waitedMs=$waitedMs " +
                                "confirmedWideIsp=${fmtZoom(confirmedNow)} " +
                                "usedWideIsp=${fmtZoom(currentWideFrameIspZoom)}"
                        )
                    }
                    waitedNs >= ISP_ZOOM_OUT_HOLD_TIMEOUT_NS -> {
                        zoomOutHoldActive = false
                        zoomOutHoldReleased = true
                        logZoomAnim(
                            "event=holdRelease gen=$generation reason=timeout waitedMs=$waitedMs " +
                                "confirmedWideIsp=${fmtZoom(confirmedNow)} " +
                                "usedWideIsp=${fmtZoom(currentWideFrameIspZoom)}"
                        )
                    }
                    else -> {
                        // Hold strictly before motion: elapsed stays 0 and start zoom never moves.
                        animElapsed = 0.0f
                        renderedLogZoom = startLogZoom
                        return ZoomStepResult(
                            exp(startLogZoom),
                            startLogZoom,
                            targetZoom,
                            true,
                            dt,
                            heldByIspZoom = true,
                            generation = generation,
                            settledGeneration = -1L
                        )
                    }
                }
            }

            // Elapsed advances monotonically and is clamped to [0, animDuration].
            val nextElapsed = (animElapsed + dt).coerceIn(0.0f, animDuration.coerceAtLeast(0.0f))
            val finished = animDuration <= 0.0f || nextElapsed >= animDuration
            if (finished) {
                renderedLogZoom = targetLogZoom
                animElapsed = animDuration.coerceAtLeast(0.0f)
                val wasPresetForGeneration = isPresetAnimationActive &&
                    presetAnimationGeneration == generation
                isAnimating = false
                isPresetAnimationActive = false
                val completedPreset = wasPresetForGeneration &&
                    !(zoomOutHoldActive && !zoomOutHoldReleased) &&
                    animElapsed >= activeAnimDurationSec &&
                    lastSettledGeneration < generation
                return ZoomStepResult(
                    exp(renderedLogZoom),
                    renderedLogZoom,
                    targetZoom,
                    false,
                    dt,
                    heldByIspZoom = false,
                    generation = generation,
                    settledGeneration = if (completedPreset) generation else -1L
                )
            }
            animElapsed = nextElapsed
            val t = (animElapsed / animDuration).coerceIn(0.0f, 1.0f)
            val easedT = activeAnimEasing.evaluate(t)
            renderedLogZoom = startLogZoom + (targetLogZoom - startLogZoom) * easedT
            return ZoomStepResult(
                exp(renderedLogZoom),
                renderedLogZoom,
                targetZoom,
                true,
                dt,
                generation = generation,
                settledGeneration = -1L
            )
        }
    }

    private fun drawToEncoderSurface(
        nowNs: Long,
        wideScale: Float,
        wideOffsetX: Float,
        wideOffsetY: Float,
        ultraScale: Float,
        ultraOffsetX: Float,
        ultraOffsetY: Float,
        ultraMix: Float
    ) {
        val inputSurface = encoderInputSurface ?: return
        if (!inputSurface.isValid) return

        val display: EGLDisplay = EGL14.eglGetCurrentDisplay()
        val context: EGLContext = EGL14.eglGetCurrentContext()
        val prevDrawSurface: EGLSurface = EGL14.eglGetCurrentSurface(EGL14.EGL_DRAW)
        val prevReadSurface: EGLSurface = EGL14.eglGetCurrentSurface(EGL14.EGL_READ)

        if (display == EGL14.EGL_NO_DISPLAY || context == EGL14.EGL_NO_CONTEXT) {
            return
        }

        if (encoderEglSurface == EGL14.EGL_NO_SURFACE) {
            val cfg = eglConfig ?: resolveRecordableEglConfig() ?: return
            eglConfig = cfg
            val surfaceAttribs = intArrayOf(EGL14.EGL_NONE)
            encoderEglSurface = EGL14.eglCreateWindowSurface(
                display,
                cfg,
                inputSurface,
                surfaceAttribs,
                0
            )
            if (encoderEglSurface == EGL14.EGL_NO_SURFACE) {
                Log.e(TAG, "Failed to create encoder EGLSurface: 0x${Integer.toHexString(EGL14.eglGetError())}")
                return
            }
        }

        if (!EGL14.eglMakeCurrent(display, encoderEglSurface, encoderEglSurface, context)) {
            Log.e(TAG, "eglMakeCurrent(encoderEglSurface) failed")
            return
        }

        try {
            System.arraycopy(encoderRotateMatrix, 0, finalEncoderMvpMatrix, 0, 16)
            GLES20.glViewport(0, 0, encoderVideoWidth, encoderVideoHeight)
            GLES20.glClearColor(0f, 0f, 0f, 1f)
            GLES20.glClear(GLES20.GL_COLOR_BUFFER_BIT)

            // Unified rendering path - EIS is now handled inside drawUnifiedQuad
            // In Action Mode, use dedicated Action Mode EIS matrices for recording
            drawUnifiedQuad(
                mvpMatrix = finalEncoderMvpMatrix,
                wideScale = wideScale,
                wideOffsetX = wideOffsetX,
                wideOffsetY = wideOffsetY,
                ultraScale = ultraScale,
                ultraOffsetX = ultraOffsetX,
                ultraOffsetY = ultraOffsetY,
                ultraMix = ultraMix,
                useActionEis = isActionModeEnabled
            )

            // Smooth monotonic PTS pacing gently steered toward wall clock to prevent 100ms drift snaps
            val stepNs = recordConstantStepNs
            val wallPtsNs = (nowNs - recordingStartTimeNs).coerceAtLeast(0L)
            val ptsNs = if (lastVideoPtsNs < 0L) {
                wallPtsNs
            } else {
                val steppedPtsNs = lastVideoPtsNs + stepNs
                val driftNs = wallPtsNs - steppedPtsNs
                if (abs(driftNs) > RECORD_MAX_DRIFT_NS) {
                    max(wallPtsNs, lastVideoPtsNs + 16_666_667L)
                } else {
                    val correctionNs = (driftNs / 4L).coerceIn(-4_000_000L, 4_000_000L)
                    max(lastVideoPtsNs + 16_666_667L, steppedPtsNs + correctionNs)
                }
            }
            lastVideoPtsNs = ptsNs

            EGLExt.eglPresentationTimeANDROID(display, encoderEglSurface, ptsNs)
            EGL14.eglSwapBuffers(display, encoderEglSurface)
        } finally {
            EGL14.eglMakeCurrent(display, prevDrawSurface, prevReadSurface, context)
            GLES20.glViewport(0, 0, viewWidth, viewHeight)
        }
    }

    private fun captureOffscreenFrame(
        width: Int,
        height: Int,
        wideScale: Float,
        wideOffsetX: Float,
        wideOffsetY: Float,
        ultraScale: Float,
        ultraOffsetX: Float,
        ultraOffsetY: Float,
        ultraMix: Float,
        callback: (ByteBuffer, Int, Int) -> Unit
    ) {
        val fboIds = IntArray(1)
        val texIds = IntArray(1)
        GLES20.glGenFramebuffers(1, fboIds, 0)
        GLES20.glGenTextures(1, texIds, 0)
        val fbo = fboIds[0]
        val tex = texIds[0]

        try {
            GLES20.glBindTexture(GLES20.GL_TEXTURE_2D, tex)
            GLES20.glTexImage2D(
                GLES20.GL_TEXTURE_2D,
                0,
                GLES20.GL_RGBA,
                width,
                height,
                0,
                GLES20.GL_RGBA,
                GLES20.GL_UNSIGNED_BYTE,
                null
            )
            GLES20.glTexParameteri(GLES20.GL_TEXTURE_2D, GLES20.GL_TEXTURE_MIN_FILTER, GLES20.GL_LINEAR)
            GLES20.glTexParameteri(GLES20.GL_TEXTURE_2D, GLES20.GL_TEXTURE_MAG_FILTER, GLES20.GL_LINEAR)
            GLES20.glTexParameteri(GLES20.GL_TEXTURE_2D, GLES20.GL_TEXTURE_WRAP_S, GLES20.GL_CLAMP_TO_EDGE)
            GLES20.glTexParameteri(GLES20.GL_TEXTURE_2D, GLES20.GL_TEXTURE_WRAP_T, GLES20.GL_CLAMP_TO_EDGE)
            GLES20.glBindTexture(GLES20.GL_TEXTURE_2D, 0)

            GLES20.glBindFramebuffer(GLES20.GL_FRAMEBUFFER, fbo)
            GLES20.glFramebufferTexture2D(
                GLES20.GL_FRAMEBUFFER,
                GLES20.GL_COLOR_ATTACHMENT0,
                GLES20.GL_TEXTURE_2D,
                tex,
                0
            )

            // Vertical flip so glReadPixels (bottom-up) yields top-down RGBA rows for Android Bitmap
            Matrix.setIdentityM(captureMvpMatrix, 0)
            Matrix.scaleM(captureMvpMatrix, 0, 1.0f, -1.0f, 1.0f)

            GLES20.glViewport(0, 0, width, height)
            GLES20.glClear(GLES20.GL_COLOR_BUFFER_BIT)
            drawUnifiedQuad(
                mvpMatrix = captureMvpMatrix,
                wideScale = wideScale,
                wideOffsetX = wideOffsetX,
                wideOffsetY = wideOffsetY,
                ultraScale = ultraScale,
                ultraOffsetX = ultraOffsetX,
                ultraOffsetY = ultraOffsetY,
                ultraMix = ultraMix
            )
            GLES20.glFinish()

            val buffer = ByteBuffer.allocateDirect(width * height * 4).order(ByteOrder.nativeOrder())
            buffer.position(0)
            GLES20.glReadPixels(0, 0, width, height, GLES20.GL_RGBA, GLES20.GL_UNSIGNED_BYTE, buffer)
            buffer.rewind()
            callback(buffer, width, height)
        } finally {
            GLES20.glBindFramebuffer(GLES20.GL_FRAMEBUFFER, 0)
            GLES20.glViewport(0, 0, viewWidth, viewHeight)
            GLES20.glDeleteTextures(1, texIds, 0)
            GLES20.glDeleteFramebuffers(1, fboIds, 0)
        }
    }

    private fun resetEisComputationCache() {
        eisComputedFrameTsWide = Long.MIN_VALUE
        eisComputedFrameTsUltra = Long.MIN_VALUE
        eisComputedGyroOffsetNs = Long.MIN_VALUE
        eisComputedViewWidth = -1
        eisComputedViewHeight = -1
        eisComputedRollTestMode = RollTestMode.OFF
        eisComputedRollSignFlip = false
        eisComputedDisableHighPass = false
        eisComputedExposureWide = Long.MIN_VALUE
        eisComputedSkewWide = Long.MIN_VALUE
        eisComputedExposureUltra = Long.MIN_VALUE
        eisComputedSkewUltra = Long.MIN_VALUE
        eisComputedRsFactorWide = Float.NaN
        eisComputedRsFactorUltra = Float.NaN
        eisComputedWideOpticalScale = Float.NaN
        eisComputedWideVertexZoom = Float.NaN
        eisComputedUltraOpticalScale = Float.NaN
        eisComputedActionModeEnabled = false
        eisComputedActionCropScale = Float.NaN
        eisComputedRsV2 = rsV2Enabled
        eisDebugWide.targetTsNs = 0L
        eisDebugWide.shiftXBeforeClamp = 0f
        eisDebugWide.shiftYBeforeClamp = 0f
        eisDebugWide.shiftXAfterClamp = 0f
        eisDebugWide.shiftYAfterClamp = 0f
        eisDebugWide.rollDeg = 0f
        eisDebugWide.corrPitch = 0f
        eisDebugWide.corrYaw = 0f
        eisDebugWide.corrRoll = 0f
        eisDebugUltra.targetTsNs = 0L
        eisDebugUltra.shiftXBeforeClamp = 0f
        eisDebugUltra.shiftYBeforeClamp = 0f
        eisDebugUltra.shiftXAfterClamp = 0f
        eisDebugUltra.shiftYAfterClamp = 0f
        eisDebugUltra.rollDeg = 0f
        eisDebugUltra.corrPitch = 0f
        eisDebugUltra.corrYaw = 0f
        eisDebugUltra.corrRoll = 0f
        actionEisRowDebugUltra.targetTsNs = 0L
        actionEisRowDebugUltra.shiftXBeforeClamp = 0f
        actionEisRowDebugUltra.shiftYBeforeClamp = 0f
        actionEisRowDebugUltra.shiftXAfterClamp = 0f
        actionEisRowDebugUltra.shiftYAfterClamp = 0f
        actionEisRowDebugUltra.rollDeg = 0f
        actionEisRowDebugUltra.corrPitch = 0f
        actionEisRowDebugUltra.corrYaw = 0f
        actionEisRowDebugUltra.corrRoll = 0f
        // Reset velocity envelope state
        velEnvPitch = 0f
        velEnvYaw = 0f
        velEnvRoll = 0f
    }

    // Compute EIS matrix for a specific stream (Wide or Ultra).
    // Target time = SurfaceTexture.timestamp + gyro lookup offset.
    private fun resetEisDebug(debug: EisFrameDebug) {
        debug.targetTsNs = 0L
        debug.shiftXBeforeClamp = 0f
        debug.shiftYBeforeClamp = 0f
        debug.shiftXAfterClamp = 0f
        debug.shiftYAfterClamp = 0f
        debug.rollDeg = 0f
        debug.corrPitch = 0f
        debug.corrYaw = 0f
        debug.corrRoll = 0f
        debug.outYaw = 0f
        debug.outPitch = 0f
        debug.outRoll = 0f
        debug.guardScaleK = 1f
        debug.effectiveFcYaw = 0f
        debug.effectiveFcPitch = 0f
        debug.effectiveFcRoll = 0f
        debug.rsKPitch = 1f
        debug.rsKYaw = 1f
    }

    private fun isMatrixIdentity(m: FloatArray): Boolean {
        for (i in 0 until 16) {
            val expected = if (i % 5 == 0) 1.0f else 0.0f
            if (abs(m[i] - expected) > 1e-5f) return false
        }
        return true
    }

    /**
     * Computes the primary (mid-exposure) EIS matrix plus one matrix per row
     * boundary for rolling-shutter compensation.
     *
     * Strategy:
     * 1. Compute center pose ONCE at mid-frame timestamp using the full high-pass
     *    filter + Limiter v2 + clamping with 15% safety margin (85% of maxNdcShift).
     *    This handles handheld shake and intentional panning/tilting.
     * 2. For each strip, compute the raw integrated angle delta between the strip
     *    timestamp and the center timestamp. This delta represents the pure
     *    rolling-shutter intra-frame rotation (no filtering, no limiting).
     * 3. Add the RS delta to the center pose, then build the strip matrix with
     *    full margin. This ensures all strips shift affinely → no jelly.
     */
    private fun computeEisForStream(
        eisMatrix: FloatArray,
        rowMatrices: Array<FloatArray>,
        frameTsNs: Long,
        exposureNs: Long,
        skewNs: Long,
        isWide: Boolean,
        opticalScaleInTexture: Float,
        postEisVertexZoom: Float,
        digitalZoom: Float,  // Effective digital zoom for RS damping (>= 1.0f)
        debug: EisFrameDebug,
        rowDebug: EisFrameDebug
    ): Long {
        val perspState = if (isWide) perspWide else perspUltra
        perspState.valid = false
        if (frameTsNs == 0L) {
            Matrix.setIdentityM(eisMatrix, 0)
            for (row in rowMatrices) Matrix.setIdentityM(row, 0)
            resetEisDebug(debug)
            return 0L
        }
        val capturePersp = !isActionModeEnabled && !actionModePendingExitToWide &&
            !isCalibrationMode && isEisEffectivelyEnabled && rsV2Enabled

        // Base lookup = frame timestamp + half the exposure + half the readout skew,
        // i.e. the temporal centre of the exposure window.
        val midFrameOffsetNs = (exposureNs + skewNs) / 2L
        val midFrameTimestampNs =
            (frameTsNs + midFrameOffsetNs + gyroOffsetNs).coerceAtLeast(0L)

        // --- 1. Center pose: high-pass + Limiter v2 with 15% safety margin ---
        val rollTestMode = eisRollTestMode
        val isRollTest = rollTestMode != RollTestMode.OFF

        var centerPitchRad: Float
        var centerYawRad: Float
        var centerRollRad: Float
        if (isRollTest) {
            centerPitchRad = 0f
            centerYawRad = 0f
            centerRollRad = 0f
            lastLookupFcPitch = 0f
            lastLookupFcYaw = 0f
            lastLookupFcRoll = 0f
        } else {
            correctionAt(midFrameTimestampNs, lastCorr, true)
            centerPitchRad = lastCorr[0]
            centerYawRad = lastCorr[1]
            centerRollRad = lastCorr[2]
        }
        val centerFcPitch = lastLookupFcPitch
        val centerFcYaw = lastLookupFcYaw
        val centerFcRoll = lastLookupFcRoll

        // Also get raw integrated angles at center for RS delta reference (smoothed ~12 ms boxcar)
        val centerRaw = FloatArray(3)
        rawIntegratedAtSmoothed(midFrameTimestampNs, centerRaw)

        // Build center matrix with 15% safety margin (leave room for RS strips)
        buildEisMatrixFromPose(
            eisMatrix = eisMatrix,
            pitchRad = centerPitchRad,
            yawRad = centerYawRad,
            rollRad = centerRollRad,
            centerRawPitch = centerRaw[0],
            centerRawYaw = centerRaw[1],
            centerRawRoll = centerRaw[2],
            isWide = isWide,
            opticalScaleInTexture = opticalScaleInTexture,
            postEisVertexZoom = postEisVertexZoom,
            debug = debug,
            targetTimeNs = midFrameTimestampNs,
            clampMarginFactor = 0.85f  // 15% margin for RS strips
        )
        debug.effectiveFcYaw = centerFcYaw
        debug.effectiveFcPitch = centerFcPitch
        debug.effectiveFcRoll = centerFcRoll

        // --- 2. Per-strip rolling-shutter compensation ---
        val rsFactorBase = if (isWide) wideRsFactor else ultraRsFactor

        // Additional damping in Action Mode when crop > 1.25x (20mm+ equivalent)
        val actionModeDamp = if (isActionModeEnabled && !isWide && actionCropScale > 1.25f) {
            1.0f / actionCropScale.pow(0.5f)
        } else 1.0f

        // Pre-compute crop scale and half-FOVs for RS clamping
        val cropScale = if (isWide) {
            EIS_CROP_SCALE_WIDE
        } else if (isActionModeEnabled || actionModePendingExitToWide) {
            actionCropScale
        } else {
            EIS_CROP_SCALE_ULTRA
        }
        val effectiveOpticalScale = opticalScaleInTexture.coerceAtLeast(1.0f)

        val (halfFovLong, halfFovShort) = if (isWide) {
            WIDE_HALF_FOV_LONG_RAD to WIDE_HALF_FOV_SHORT_RAD
        } else {
            ULTRA_HALF_FOV_LONG_RAD to ULTRA_HALF_FOV_SHORT_RAD
        }
        val isPortrait = viewHeight >= viewWidth
        val halfFovX = if (isPortrait) halfFovShort else halfFovLong
        val halfFovY = if (isPortrait) halfFovLong else halfFovShort

        if (rsV2Enabled) {
            // RS v2: 24 strips, direct rawIntegratedAtSmoothed(t_i) - A_c, uniform per-axis k scaling, no zoomDamp
            val effectiveRsFactor = rsFactorBase * actionModeDamp
            val rowStrips = EIS_ROW_STRIPS
            val rowMatrixCount = EIS_ROW_MATRIX_COUNT

            var maxAbsDPitch = 0f
            var maxAbsDYaw = 0f
            for (i in 0 until rowMatrixCount) {
                val fraction = -0.5f + i.toFloat() / rowStrips.toFloat()
                val offsetNs = (fraction.toDouble() * skewNs.toDouble() * effectiveRsFactor.toDouble()).toLong()
                val rowTimestampNs = (midFrameTimestampNs + offsetNs).coerceAtLeast(0L)
                rsRowTsBuf[i] = rowTimestampNs
                rawIntegratedAtSmoothed(rowTimestampNs, rsTempRaw)
                val dPitch = rsTempRaw[0] - centerRaw[0]
                val dYaw = rsTempRaw[1] - centerRaw[1]
                rsDPitchBuf[i] = dPitch
                rsDYawBuf[i] = dYaw
                val absP = abs(dPitch)
                val absY = abs(dYaw)
                if (absP > maxAbsDPitch) maxAbsDPitch = absP
                if (absY > maxAbsDYaw) maxAbsDYaw = absY
            }

            val maxDYaw = (RS_BUDGET * tan(halfFovX) / (cropScale * effectiveOpticalScale)).toFloat()
            val maxDPitch = (RS_BUDGET * tan(halfFovY) / (cropScale * effectiveOpticalScale)).toFloat()
            val kPitch = if (maxAbsDPitch > 1e-9f) min(1.0f, maxDPitch / maxAbsDPitch) else 1.0f
            val kYaw = if (maxAbsDYaw > 1e-9f) min(1.0f, maxDYaw / maxAbsDYaw) else 1.0f
            debug.rsKPitch = kPitch
            debug.rsKYaw = kYaw

            for (i in 0 until rowMatrixCount) {
                val dPitch = kPitch * rsDPitchBuf[i]
                val dYaw = kYaw * rsDYawBuf[i]
                buildEisMatrixFromPose(
                    eisMatrix = rowMatrices[i],
                    pitchRad = centerPitchRad + dPitch,
                    yawRad = centerYawRad + dYaw,
                    rollRad = centerRollRad,
                    centerRawPitch = centerRaw[0] + dPitch,
                    centerRawYaw = centerRaw[1] + dYaw,
                    centerRawRoll = centerRaw[2],
                    isWide = isWide,
                    opticalScaleInTexture = opticalScaleInTexture,
                    postEisVertexZoom = postEisVertexZoom,
                    debug = rowDebug,
                    targetTimeNs = rsRowTsBuf[i],
                    clampMarginFactor = 1.0f,
                    perspState = if (capturePersp) perspState else null,
                    perspRowIndex = i
                )
            }
            if (capturePersp) {
                finalizePerspectiveMeshState(perspState, debug)
            }
        } else {
            // Legacy RS (RS v2 OFF): exact previous behavior (10 strips, zoomDamp, omega tanh, per-strip coerceIn)
            val zoomDamp = 1.0f / digitalZoom.coerceAtLeast(1.0f).pow(0.75f)
            val effectiveRsFactor = rsFactorBase * zoomDamp * actionModeDamp

            val omegaWindowNs = 8_000_000L
            val rawBefore = FloatArray(3)
            val rawAfter = FloatArray(3)
            rawIntegratedAtSmoothed(midFrameTimestampNs - omegaWindowNs, rawBefore)
            rawIntegratedAtSmoothed(midFrameTimestampNs + omegaWindowNs, rawAfter)
            val omegaPitch = (rawAfter[0] - rawBefore[0]) / 0.016f
            val omegaYaw = (rawAfter[1] - rawBefore[1]) / 0.016f

            val omegaLimit = 3.5f
            val clampedOmegaPitch = omegaLimit * tanh(omegaPitch / omegaLimit)
            val clampedOmegaYaw = omegaLimit * tanh(omegaYaw / omegaLimit)

            val effectiveSkewSec = (skewNs * 1e-9f) * effectiveRsFactor

            val maxRsShift = 0.035f
            val maxDYaw = (maxRsShift * tan(halfFovX) / (cropScale * effectiveOpticalScale)).toFloat()
            val maxDPitch = (maxRsShift * tan(halfFovY) / (cropScale * effectiveOpticalScale)).toFloat()
            debug.rsKPitch = 1f
            debug.rsKYaw = 1f

            val totalCorr = FloatArray(3)
            val legacyStrips = LEGACY_EIS_ROW_STRIPS
            val legacyMatrixCount = legacyStrips + 1

            for (i in 0 until legacyMatrixCount) {
                val fraction = -0.5f + i.toFloat() / legacyStrips.toFloat()
                val dPitch = (clampedOmegaPitch * fraction * effectiveSkewSec).coerceIn(-maxDPitch, maxDPitch)
                val dYaw = (clampedOmegaYaw * fraction * effectiveSkewSec).coerceIn(-maxDYaw, maxDYaw)
                val dRoll = 0f

                totalCorr[0] = centerPitchRad + dPitch
                totalCorr[1] = centerYawRad + dYaw
                totalCorr[2] = centerRollRad + dRoll

                val offsetNs = (fraction.toDouble() * skewNs.toDouble() * effectiveRsFactor.toDouble()).toLong()
                val rowTimestampNs = (midFrameTimestampNs + offsetNs).coerceAtLeast(0L)

                buildEisMatrixFromPose(
                    eisMatrix = rowMatrices[i],
                    pitchRad = totalCorr[0],
                    yawRad = totalCorr[1],
                    rollRad = totalCorr[2],
                    centerRawPitch = centerRaw[0] + dPitch,
                    centerRawYaw = centerRaw[1] + dYaw,
                    centerRawRoll = centerRaw[2],
                    isWide = isWide,
                    opticalScaleInTexture = opticalScaleInTexture,
                    postEisVertexZoom = postEisVertexZoom,
                    debug = rowDebug,
                    targetTimeNs = rowTimestampNs,
                    clampMarginFactor = 1.0f
                )
            }
        }
        return midFrameOffsetNs
    }

    /**
     * Computes dedicated Action Mode EIS matrices for recording.
     * Uses heavy-damping 3-axis pure-gyroscope high-pass with:
     * - Pitch/Yaw: fcMin=0.16 Hz, fcMax=1.15 Hz (opens only during fast pans > 25°/s)
     * - Roll: fc=0.14 Hz (damps walking sway without horizon lock)
     * - Linear RS shear only (dRollRs=0f) using 14.5 ms Ultrawide 1080p readout
     * - 4-corner black-edge safety via tanh soft-knee + blackEdgeGuardScale (max |u|,|v| <= 0.985f)
     * - Preview shows static 1.3x crop; stabilization only applied to encoder stream
     */
    private fun computeActionModeEis(
        frameTsNs: Long,
        exposureNs: Long,
        skewNs: Long,
        opticalScaleInTexture: Float,
        ultraScale: Float
    ) {
        if (frameTsNs == 0L) {
            Matrix.setIdentityM(actionEisMatrixUltra, 0)
            for (row in actionEisRowMatricesUltra) Matrix.setIdentityM(row, 0)
            resetEisDebug(actionEisRowDebugUltra)
            return
        }

        // Base lookup = frame timestamp + half the exposure + half the readout skew
        val midFrameOffsetNs = (exposureNs + skewNs) / 2L
        val midFrameTimestampNs = (frameTsNs + midFrameOffsetNs + gyroOffsetNs).coerceAtLeast(0L)

        // --- 1. Center pose: Action Mode dedicated high-pass with stronger damping ---
        val rollTestMode = eisRollTestMode
        val isRollTest = rollTestMode != RollTestMode.OFF

        var centerPitchRad: Float
        var centerYawRad: Float
        var centerRollRad: Float
        if (isRollTest) {
            centerPitchRad = 0f
            centerYawRad = 0f
            centerRollRad = 0f
        } else {
            // Use dedicated Action Mode high-pass filter with fcMin=0.16, fcMax=1.15
            correctionAtActionMode(midFrameTimestampNs, lastCorr, true)
            centerPitchRad = lastCorr[0]
            centerYawRad = lastCorr[1]
            centerRollRad = lastCorr[2]
        }

        // Raw integrated angles at center for RS delta reference (smoothed ~12 ms boxcar)
        val centerRaw = FloatArray(3)
        rawIntegratedAtSmoothed(midFrameTimestampNs, centerRaw)

        // Build center matrix with 15% safety margin
        buildActionEisMatrixFromPose(
            eisMatrix = actionEisMatrixUltra,
            pitchRad = centerPitchRad,
            yawRad = centerYawRad,
            rollRad = centerRollRad,
            centerRawPitch = centerRaw[0],
            centerRawYaw = centerRaw[1],
            centerRawRoll = centerRaw[2],
            opticalScaleInTexture = opticalScaleInTexture,
            postEisVertexZoom = 1.0f,  // outer zoom locked to 1.0f in Action Mode
            debug = actionEisRowDebugUltra,
            targetTimeNs = midFrameTimestampNs,
            clampMarginFactor = 0.85f
        )

        // --- 2. Per-strip: continuous linear rolling-shutter shear from frame-wide angular velocity ---
        // Use fixed 1.3x crop scale for Action Mode
        val cropScale = ACTION_MODE_CROP_SCALE
        val effectiveOpticalScale = opticalScaleInTexture.coerceAtLeast(1.0f)
        val effectiveSkewSec = (skewNs * 1e-9f) * (ultraRsFactor * (1.0f / cropScale.coerceAtLeast(1.0f).pow(0.75f)))

        // Compute frame-wide smoothed angular velocity over symmetric 16 ms window
        val omegaWindowNs = 8_000_000L
        val rawBefore = FloatArray(3)
        val rawAfter = FloatArray(3)
        rawIntegratedAtSmoothed(midFrameTimestampNs - omegaWindowNs, rawBefore)
        rawIntegratedAtSmoothed(midFrameTimestampNs + omegaWindowNs, rawAfter)
        val omegaPitch = (rawAfter[0] - rawBefore[0]) / 0.016f  // rad/s
        val omegaYaw = (rawAfter[1] - rawBefore[1]) / 0.016f    // rad/s

        // Smooth clamp omega to ±3.5 rad/s (~200 deg/s) using tanh
        val omegaLimit = 3.5f
        val clampedOmegaPitch = omegaLimit * tanh(omegaPitch / omegaLimit)
        val clampedOmegaYaw = omegaLimit * tanh(omegaYaw / omegaLimit)

        // Lens half-FOVs for Ultrawide in portrait
        val halfFovX = ULTRA_HALF_FOV_SHORT_RAD
        val halfFovY = ULTRA_HALF_FOV_LONG_RAD

        // Max per-axis RS shift in NDC for safety guard (3.5% half-screen)
        val maxRsShift = 0.035f
        val maxDYaw = (maxRsShift * tan(halfFovX) / (cropScale * effectiveOpticalScale)).toFloat()
        val maxDPitch = (maxRsShift * tan(halfFovY) / (cropScale * effectiveOpticalScale)).toFloat()

        val totalCorr = FloatArray(3)

        // Build continuous shear at each of the 11 strip boundaries (k = 0..10)
        for (i in 0 until EIS_ROW_MATRIX_COUNT) {
            val fraction = -0.5f + i.toFloat() / EIS_ROW_STRIPS.toFloat()

            // Continuous linear shear: dAngle = omega * (fraction * effectiveSkewSec)
            val dPitch = (clampedOmegaPitch * fraction * effectiveSkewSec).coerceIn(-maxDPitch, maxDPitch)
            val dYaw = (clampedOmegaYaw * fraction * effectiveSkewSec).coerceIn(-maxDYaw, maxDYaw)
            val dRoll = 0f  // HARD-SET: remove per-strip roll rotation

            // Total correction = center (filtered) + continuous RS shear
            totalCorr[0] = centerPitchRad + dPitch
            totalCorr[1] = centerYawRad + dYaw
            totalCorr[2] = centerRollRad + dRoll

            // Boundary timestamp for debug
            val offsetNs = (fraction.toDouble() * skewNs.toDouble() * ultraRsFactor.toDouble()).toLong()
            val rowTimestampNs = (midFrameTimestampNs + offsetNs).coerceAtLeast(0L)

            // Build strip matrix with full margin
            buildActionEisMatrixFromPose(
                eisMatrix = actionEisRowMatricesUltra[i],
                pitchRad = totalCorr[0],
                yawRad = totalCorr[1],
                rollRad = totalCorr[2],
                centerRawPitch = centerRaw[0] + dPitch,
                centerRawYaw = centerRaw[1] + dYaw,
                centerRawRoll = centerRaw[2],
                opticalScaleInTexture = opticalScaleInTexture,
                postEisVertexZoom = 1.0f,
                debug = actionEisRowDebugUltra,
                targetTimeNs = rowTimestampNs,
                clampMarginFactor = 1.0f
            )
        }
    }

    /**
     * Builds an EIS matrix for Action Mode recording with 4-corner black-edge safety.
     * Uses tanh soft-knee compression and blackEdgeGuardScale to enforce max(|u|,|v|) <= 0.985f.
     */
    private fun buildActionEisMatrixFromPose(
        eisMatrix: FloatArray,
        pitchRad: Float,
        yawRad: Float,
        rollRad: Float,
        centerRawPitch: Float,
        centerRawYaw: Float,
        centerRawRoll: Float,
        opticalScaleInTexture: Float,
        postEisVertexZoom: Float,
        debug: EisFrameDebug,
        targetTimeNs: Long,
        clampMarginFactor: Float
    ) {
        val rollTestMode = eisRollTestMode
        val isRollTest = rollTestMode != RollTestMode.OFF

        // Action Mode: fixed 1.3x crop from 16mm Ultrawide
        val cropScale = ACTION_MODE_CROP_SCALE
        val effectiveVertexZoom = postEisVertexZoom.coerceAtLeast(1.0f)
        val effectiveOpticalScale = opticalScaleInTexture.coerceAtLeast(1.0f)
        val maxNdcShift = ((cropScale - (1.0f / effectiveVertexZoom)).coerceAtLeast(0f)) * clampMarginFactor

        // Ultrawide half-FOVs for portrait (display is 9:16)
        val halfFovX = ULTRA_HALF_FOV_SHORT_RAD
        val halfFovY = ULTRA_HALF_FOV_LONG_RAD

        // 1:1 optical projection in texture crop space
        val shiftXBeforeClamp = if (isRollTest) {
            0f
        } else {
            (-cropScale * effectiveOpticalScale * tan(yawRad) / tan(halfFovX)).toFloat()
        }
        val shiftYBeforeClamp = if (isRollTest) {
            0f
        } else {
            (cropScale * effectiveOpticalScale * tan(pitchRad) / tan(halfFovY)).toFloat()
        }
        var tx = shiftXBeforeClamp.coerceIn(-maxNdcShift, maxNdcShift)
        var ty = shiftYBeforeClamp.coerceIn(-maxNdcShift, maxNdcShift)

        // Roll limit: pure gyro high-pass at ACTION_ROLL_FC_HZ, apply roll sign flip
        val rollLimitRad = ACTION_ROLL_FC_HZ * 10f  // ~0.14 rad/s equivalent limit
        val rawRollDeg = if (isRollTest) {
            rollTestMode.fixedRollDeg
        } else {
            val rollClamped = rollRad.coerceIn(-rollLimitRad, rollLimitRad)
            Math.toDegrees((-rollClamped).toDouble()).toFloat()
        }
        val rollDeg = if (eisRollSignFlip) -rawRollDeg else rawRollDeg

        // Action Mode black-edge guard: tanh soft-knee + blackEdgeGuardScale
        // Enforces max(|u|, |v|) <= ACTION_BLACK_EDGE_MARGIN (0.985f)
        var guardScaleK = 1f
        val theta = Math.toRadians(rollDeg.toDouble()).toFloat()
        guardScaleK = blackEdgeGuardScale(
            thetaRad = theta,
            tx = tx * effectiveVertexZoom,
            ty = ty * effectiveVertexZoom,
            crop = cropScale * effectiveVertexZoom
        )
        tx *= guardScaleK
        ty *= guardScaleK

        Matrix.setIdentityM(eisMatrix, 0)

        // T * S⁻¹ * R * S * Crop
        Matrix.translateM(eisMatrix, 0, tx, ty, 0f)
        val aspect = viewWidth.toFloat() / viewHeight.coerceAtLeast(1).toFloat()
        Matrix.scaleM(eisMatrix, 0, 1f / aspect, 1f, 1f)
        Matrix.rotateM(eisMatrix, 0, rollDeg, 0f, 0f, 1f)
        Matrix.scaleM(eisMatrix, 0, aspect, 1f, 1f)
        Matrix.scaleM(eisMatrix, 0, cropScale, cropScale, 1f)

        // Log exactly what was used to build eisMatrix
        debug.targetTsNs = targetTimeNs
        debug.shiftXBeforeClamp = shiftXBeforeClamp
        debug.shiftYBeforeClamp = shiftYBeforeClamp
        debug.shiftXAfterClamp = tx
        debug.shiftYAfterClamp = ty
        debug.rollDeg = rollDeg
        debug.corrPitch = pitchRad
        debug.corrYaw = yawRad
        debug.corrRoll = rollRad
        debug.outYaw = yawRad
        debug.outPitch = pitchRad
        debug.outRoll = rollRad
        debug.guardScaleK = guardScaleK
    }

    /**
     * Builds an EIS matrix from given pose angles (radians).
     * Separated from computeEisMatrixAtTarget to avoid re-running filters per strip.
     *
     * @param clampMarginFactor 1.0 = full margin (cropScale-1), 0.85 = 15% safety margin
     */
    private fun buildEisMatrixFromPose(
        eisMatrix: FloatArray,
        pitchRad: Float,
        yawRad: Float,
        rollRad: Float,
        centerRawPitch: Float,
        centerRawYaw: Float,
        centerRawRoll: Float,
        isWide: Boolean,
        opticalScaleInTexture: Float,
        postEisVertexZoom: Float,
        debug: EisFrameDebug,
        targetTimeNs: Long,
        clampMarginFactor: Float,
        perspState: PerspectiveMeshState? = null,
        perspRowIndex: Int = 0
    ) {
        val rollTestMode = eisRollTestMode
        val isRollTest = rollTestMode != RollTestMode.OFF

        // Select crop scale based on lens
        // In Action Mode, use actionCropScale for Ultrawide (up to 1.75x for 28mm equivalent)
        val cropScale = if (isWide) {
            EIS_CROP_SCALE_WIDE
        } else if (isActionModeEnabled || actionModePendingExitToWide) {
            actionCropScale  // 1.05f..1.75f (16mm..28mm equivalent)
        } else {
            EIS_CROP_SCALE_ULTRA
        }
        val effectiveVertexZoom = postEisVertexZoom.coerceAtLeast(1.0f)
        val effectiveOpticalScale = opticalScaleInTexture.coerceAtLeast(1.0f)
        val maxNdcShift = ((cropScale - (1.0f / effectiveVertexZoom)).coerceAtLeast(0f)) * clampMarginFactor

        // Lens half-FOVs by orientation for 1:1 optical projection gain
        val (halfFovLong, halfFovShort) = if (isWide) {
            WIDE_HALF_FOV_LONG_RAD to WIDE_HALF_FOV_SHORT_RAD
        } else {
            ULTRA_HALF_FOV_LONG_RAD to ULTRA_HALF_FOV_SHORT_RAD
        }
        val isPortrait = viewHeight >= viewWidth
        val halfFovX = if (isPortrait) halfFovShort else halfFovLong
        val halfFovY = if (isPortrait) halfFovLong else halfFovShort

        // 1:1 optical projection in texture crop space (scaled by any ISP/UV crop already in texture)
        val aspect = viewWidth.toFloat() / viewHeight.coerceAtLeast(1).toFloat()
        val shiftXBeforeClamp = if (isRollTest) {
            0f
        } else {
            (-cropScale * effectiveOpticalScale * tan(yawRad) / tan(halfFovX)).toFloat()
        }
        val shiftYBeforeClamp = if (isRollTest) {
            0f
        } else {
            (cropScale * effectiveOpticalScale * tan(pitchRad) / tan(halfFovY)).toFloat()
        }
        var tx = shiftXBeforeClamp.coerceIn(-maxNdcShift, maxNdcShift)
        var ty = shiftYBeforeClamp.coerceIn(-maxNdcShift, maxNdcShift)

        // Roll limit and sign.
        // Normal Video Mode gets a dedicated, wider per-lens headroom. Action Mode
        // keeps its exact previous LIMITER_V2_ROLL_L path (zero behavioral change).
        val isNormalVideoMode = !isActionModeEnabled
        val normalRollMaxRad = if (isWide) NORMAL_MAX_ROLL_WIDE_RAD else NORMAL_MAX_ROLL_ULTRA_RAD
        val maxNormalRollRad = if (isActionModeEnabled) {
            0.0f  // Action Mode uses its own roll limiting in buildActionEisMatrixFromPose
        } else {
            normalRollMaxRad
        }

        val rollLimitRad = if (isRollTest) {
            Math.toRadians(rollTestMode.fixedRollDeg.toDouble()).toFloat()
        } else if (isNormalVideoMode) {
            normalRollMaxRad
        } else {
            LIMITER_V2_ROLL_L
        }

        val rollRadClamped: Float = if (isRollTest) {
            Math.toRadians(rollTestMode.fixedRollDeg.toDouble()).toFloat()
        } else if (isNormalVideoMode) {
            // Smooth saturating knee over the last 20% toward the hard roll limit.
            softKneeSymmetric(rollRad, rollLimitRad, NORMAL_ROLL_KNEE_FRACTION)
        } else {
            // Exact previous Action Mode path: clamp to LIMITER_V2_ROLL_L, then
            // apply the existing tanh soft-knee.
            val rollKnee = 0.70f * maxNormalRollRad
            val rollClamped = rollRad.coerceIn(-rollLimitRad, rollLimitRad)
            if (abs(rollClamped) <= rollKnee) rollClamped else {
                val sign = if (rollClamped >= 0) 1.0f else -1.0f
                (sign * (rollKnee + tanh(abs(rollClamped) - rollKnee))).toFloat()
            }
        }

        val rawRollDeg = if (isRollTest) {
            rollTestMode.fixedRollDeg
        } else {
            Math.toDegrees((-rollRadClamped).toDouble()).toFloat()
        }
        val rollDeg = if (eisRollSignFlip) -rawRollDeg else rawRollDeg

        // Crop stays constant in normal Video Mode: EIS_CROP_SCALE_ULTRA / WIDE.
        // No dynamic zoom is applied for roll/pitch/yaw; blackEdgeGuardScale()
        // handles corner safety by limiting translation only.
        var guardScaleK = 1f
        val theta = Math.toRadians(rollDeg.toDouble()).toFloat()
        guardScaleK = blackEdgeGuardScale(
            thetaRad = theta,
            tx = tx * effectiveVertexZoom,
            ty = ty * effectiveVertexZoom,
            crop = cropScale * effectiveVertexZoom
        )
        tx *= guardScaleK
        ty *= guardScaleK

        Matrix.setIdentityM(eisMatrix, 0)

        // T * S⁻¹ * R * S * Crop
        Matrix.translateM(eisMatrix, 0, tx, ty, 0f)
        Matrix.scaleM(eisMatrix, 0, 1f / aspect, 1f, 1f)
        Matrix.rotateM(eisMatrix, 0, rollDeg, 0f, 0f, 1f)
        Matrix.scaleM(eisMatrix, 0, aspect, 1f, 1f)
        Matrix.scaleM(eisMatrix, 0, cropScale, cropScale, 1f)

        // Log exactly what was used to build eisMatrix.
        debug.targetTsNs = targetTimeNs
        debug.shiftXBeforeClamp = shiftXBeforeClamp
        debug.shiftYBeforeClamp = shiftYBeforeClamp
        debug.shiftXAfterClamp = tx
        debug.shiftYAfterClamp = ty
        debug.rollDeg = rollDeg
        debug.corrPitch = pitchRad
        debug.corrYaw = yawRad
        debug.corrRoll = rollRad
        debug.outYaw = yawRad
        debug.outPitch = pitchRad
        debug.outRoll = rollRad
        debug.guardScaleK = guardScaleK

        if (perspState != null) {
            perspState.yaw[perspRowIndex] = yawRad
            perspState.pitch[perspRowIndex] = pitchRad
            perspState.rollRad = Math.toRadians(rollDeg.toDouble()).toFloat()
            perspState.magnification = cropScale * effectiveOpticalScale * effectiveVertexZoom
            perspState.meshMagnification = cropScale * effectiveVertexZoom
            perspState.opticalScale = effectiveOpticalScale
            perspState.halfFovX = halfFovX
            perspState.halfFovY = halfFovY
            perspState.legacyTx[perspRowIndex] = tx * effectiveVertexZoom
            perspState.legacyTy[perspRowIndex] = ty * effectiveVertexZoom
        }
    }

    private fun computeEisMatrixAtTarget(
        eisMatrix: FloatArray,
        targetTimeNs: Long,
        isWide: Boolean,
        debug: EisFrameDebug,
        allowGyroWait: Boolean = true
    ) {
        val rollTestMode = eisRollTestMode
        val isRollTest = rollTestMode != RollTestMode.OFF

        val pitchRad: Float
        val yawRad: Float
        val rollRad: Float
        if (isRollTest) {
            // Roll test bypasses every gyro input; only the fixed roll remains.
            pitchRad = 0f
            yawRad = 0f
            rollRad = 0f
        } else {
            correctionAt(targetTimeNs, lastCorr, allowGyroWait)
            // With Limiter v2 ON the ring already stores the soft-knee out values,
            // so these are out (not raw err). With v2 OFF they are the raw (a - s)
            // high-pass correction — exact previous behavior.
            pitchRad = lastCorr[0]   // c0 (sensor X -> display vertical)
            yawRad = lastCorr[1]     // c1 (sensor Y -> display horizontal)
            rollRad = lastCorr[2]    // c2 (sensor Z -> display rotation)
        }

        // Select crop scale based on lens
        // In Action Mode, use actionCropScale for Ultrawide (up to 1.75x for 28mm equivalent)
        val cropScale = if (isWide) {
            EIS_CROP_SCALE_WIDE
        } else if (isActionModeEnabled) {
            actionCropScale  // 1.05f..1.75f (16mm..28mm equivalent)
        } else {
            EIS_CROP_SCALE_ULTRA
        }
        // Matrix is T * … * Crop, so the visible screen maps to texture as
        // x_tex = (x_clip - tx) / cropScale. Keeping the full screen inside the
        // frame therefore requires |tx|, |ty| <= cropScale - 1 (0.30 wide, 0.20 ultra, up to 0.75 in Action Mode).
        val maxNdcShift = cropScale - 1.0f

        // Lens half-FOVs by orientation for 1:1 optical projection gain
        // shift_ndc = tan(angle_rad) / tan(half_fov_rad)
        val (halfFovLong, halfFovShort) = if (isWide) {
            WIDE_HALF_FOV_LONG_RAD to WIDE_HALF_FOV_SHORT_RAD
        } else {
            ULTRA_HALF_FOV_LONG_RAD to ULTRA_HALF_FOV_SHORT_RAD
        }
        val isPortrait = viewHeight >= viewWidth
        val halfFovX = if (isPortrait) halfFovShort else halfFovLong
        val halfFovY = if (isPortrait) halfFovLong else halfFovShort

        // 1:1 optical projection in crop space: the shift is scaled by cropScale
        // so the same gyro angle produces the same on-screen displacement regardless
        // of how much the image is cropped.
        // With v2 ON these use the soft-knee out values (from the ring), not raw err.
        val shiftXBeforeClamp = if (isRollTest) {
            0f
        } else {
            (-cropScale * tan(yawRad) / tan(halfFovX)).toFloat()
        }
        val shiftYBeforeClamp = if (isRollTest) {
            0f
        } else {
            (cropScale * tan(pitchRad) / tan(halfFovY)).toFloat()
        }
        var tx = shiftXBeforeClamp.coerceIn(-maxNdcShift, maxNdcShift)
        var ty = shiftYBeforeClamp.coerceIn(-maxNdcShift, maxNdcShift)

        // Roll test uses the selected fixed roll; normal mode uses clamped gyro roll.
        // Limiter v2.1 uses LIMITER_V2_ROLL_L (~0.0349 rad / 2.0°).
        val rollLimitRad = LIMITER_V2_ROLL_L
        val rawRollDeg = if (isRollTest) {
            rollTestMode.fixedRollDeg
        } else {
            val rollClamped = rollRad.coerceIn(-rollLimitRad, rollLimitRad)
            Math.toDegrees((-rollClamped).toDouble()).toFloat()
        }
        // Debug Roll sign toggle: only the roll angle is sign-flipped. Shift values
        // and all other EIS inputs remain untouched.
        val rollDeg = if (eisRollSignFlip) -rawRollDeg else rawRollDeg

        // Limiter v2.1 black-edge guard: after roll theta and the NDC translations,
        // require the inverse-rotated screen corners to stay inside the crop. If
        // not, scale (tx, ty) by the largest k in [0,1] that satisfies both axes.
        var guardScaleK = 1f
        val theta = Math.toRadians(rollDeg.toDouble()).toFloat()
        guardScaleK = blackEdgeGuardScale(theta, tx, ty, cropScale)
        tx *= guardScaleK
        ty *= guardScaleK

        Matrix.setIdentityM(eisMatrix, 0)

        // T * S⁻¹ * R * S * Crop
        // 1. Translate in NDC (counter-motion) — outermost
        Matrix.translateM(eisMatrix, 0, tx, ty, 0f)
        val aspect = viewWidth.toFloat() / viewHeight.coerceAtLeast(1).toFloat()
        // 2. NDC → square physical space: X *= 1/aspect (S⁻¹)
        Matrix.scaleM(eisMatrix, 0, 1f / aspect, 1f, 1f)
        // 3. Rotate around Z in square space
        Matrix.rotateM(eisMatrix, 0, rollDeg, 0f, 0f, 1f)
        // 4. Square → NDC: X *= aspect (S)
        Matrix.scaleM(eisMatrix, 0, aspect, 1f, 1f)
        // 5. Crop scale — innermost
        Matrix.scaleM(eisMatrix, 0, cropScale, cropScale, 1f)

        // Log exactly what was used to build eisMatrix.
        debug.targetTsNs = targetTimeNs
        debug.shiftXBeforeClamp = shiftXBeforeClamp
        debug.shiftYBeforeClamp = shiftYBeforeClamp
        debug.shiftXAfterClamp = tx
        debug.shiftYAfterClamp = ty
        debug.rollDeg = rollDeg
        debug.corrPitch = pitchRad
        debug.corrYaw = yawRad
        debug.corrRoll = rollRad
        debug.outYaw = yawRad
        debug.outPitch = pitchRad
        debug.outRoll = rollRad
        debug.guardScaleK = guardScaleK
    }

    /**
     * Limiter v2 soft knee: linear below k = 0.6L, quadratic knee over
     * w = 2(L - k), saturating at L. Continuous at both joints (at |err| = k + w
     * the knee evaluates to exactly L).
     */
    private fun softKneeLimiter(err: Float, limitL: Float): Float {
        val knee = 0.6f * limitL
        val w = 2f * (limitL - knee)
        val magnitude = abs(err)
        if (magnitude <= knee) return err
        if (magnitude >= knee + w) return if (err < 0f) -limitL else limitL
        val sign = if (err < 0f) -1f else 1f
        return sign * (magnitude - (magnitude - knee) * (magnitude - knee) / (2f * w))
    }

    /**
     * Computes the geometric maximum roll angle (radians) for a given crop scale and aspect ratio.
     * Based on the constraint that the inverse-rotated screen corners must stay inside the crop-scaled frame:
     *   max(|u|, |v|) <= 0.985f (SAFE_EDGE_LIMIT)
     * For portrait 9:16 with sensorOrientation=90, the inverse transform gives:
     *   u = (c + s/a) + c|tx| + (s/a)|ty|
     *   v = (c + a*s) + a*s|tx| + c|ty|
     * With tx=ty=0 (pure rotation), the limits are c+s/a <= 0.985 and c+a*s <= 0.985.
     * Solving for roll angle gives the maximum geometric roll before corners are cut.
     */
    private fun blackEdgeGuardScaleMaxRoll(crop: Float, aspect: Float): Float {
        val a = aspect
        val target = SAFE_EDGE_LIMIT
        // Binary search for max roll where both u and v limits are satisfied
        var low = 0.0f
        var high = 0.5f  // ~28°, well above practical limits
        repeat(20) {
            val mid = (low + high) * 0.5f
            val c = cos(mid)
            val s = abs(sin(mid))
            val sOverA = s / a
            val aTimesS = a * s
            val uLimit = c + sOverA
            val vLimit = c + aTimesS
            if (uLimit <= target && vLimit <= target) low = mid else high = mid
        }
        return low
    }
    
    /**
     * Black-edge guard (Limiter v2): the inverse-rotated screen corners must stay
     * inside the crop-scaled frame. With a = viewWidth/viewHeight, c = cos(theta),
     * s = |sin(theta)| the texture-space extents are
     *   x: c + s/a + c|tx| + (s/a)|ty| <= crop
     *   y: c + a*s + a*s|tx| + c|ty| <= crop
     * Returns the largest k in [0,1] with (k*tx, k*ty) satisfying both; k = 0 if
     * even the rotation alone exceeds the crop.
     * Uses SAFE_EDGE_LIMIT (0.985f) as the safety threshold.
     */
    private fun blackEdgeGuardScale(thetaRad: Float, tx: Float, ty: Float, crop: Float): Float {
        val a = viewWidth.toFloat() / viewHeight.coerceAtLeast(1).toFloat()
        val c = cos(thetaRad)
        val s = abs(sin(thetaRad))
        val sOverA = s / a
        val aTimesS = a * s

        val denomX = c * abs(tx) + sOverA * abs(ty)
        val denomY = aTimesS * abs(tx) + c * abs(ty)
        val marginX = crop - c - sOverA
        val marginY = crop - c - aTimesS

        var k = 1f
        if (denomX > marginX) {
            k = if (denomX > 1e-9f) kotlin.math.min(k, (marginX / denomX).coerceIn(0f, 1f)) else 0f
        }
        if (denomY > marginY) {
            k = if (denomY > 1e-9f) kotlin.math.min(k, (marginY / denomY).coerceIn(0f, 1f)) else 0f
        }
        return k.coerceIn(0f, 1f)
    }

    /**
     * Symmetric C¹ soft-knee: linear below [kneeFraction]·limit, then smoothstep
     * saturation reaching exactly ±limit. Used for the normal-mode roll headroom so
     * roll eases into its 5.5°/8.2° limit instead of hitting a hard wall.
     */
    private fun softKneeSymmetric(value: Float, limit: Float, kneeFraction: Float): Float {
        if (limit <= 0f) return 0f
        val knee = (limit * kneeFraction).coerceIn(0f, limit)
        val magnitude = abs(value)
        if (magnitude <= knee) return value
        val width = limit - knee
        if (width <= 1e-9f) return if (value < 0f) -limit else limit
        val u = ((magnitude - knee) / width).coerceIn(0f, 1f)
        val smooth = u * u * (3f - 2f * u)
        val sign = if (value < 0f) -1f else 1f
        return sign * (knee + width * smooth)
    }

    // GyroPath interpolation: timestamp-aligned lerp in gyro clock domain.
    // If targetTs is slightly ahead of latest sample (≤6ms), spin-wait up to 5ms for next sample.
    // Returns interpolated (a - s) high-pass correction in out[3].
    private fun correctionAt(targetTimeNs: Long, out: FloatArray, allowGyroWait: Boolean = true) {
        val head = gyroHead
        if (head < 0) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            lastLookupFcPitch = 0f; lastLookupFcYaw = 0f; lastLookupFcRoll = 0f
            interpDeltaMs = 0f
            return
        }

        val sampleCount = gyroSampleCount
        if (sampleCount < 2) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            lastLookupFcPitch = 0f; lastLookupFcYaw = 0f; lastLookupFcRoll = 0f
            interpDeltaMs = 0f
            return
        }

        val searchCount = minOf(sampleCount, GYRO_RING_SIZE)
        
        // Find newest and oldest valid timestamps in the buffer
        var newestTs = 0L
        var oldestTs = Long.MAX_VALUE
        var newestIdx = -1
        var oldestIdx = -1
        
        for (i in 0 until searchCount) {
            val idx = (head - i + GYRO_RING_SIZE) % GYRO_RING_SIZE
            val ts = gyroTs[idx]
            if (ts == 0L) continue
            if (ts > newestTs) { newestTs = ts; newestIdx = idx }
            if (ts < oldestTs) { oldestTs = ts; oldestIdx = idx }
        }
        
        if (newestIdx == -1 || oldestIdx == -1) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            lastLookupFcPitch = 0f; lastLookupFcYaw = 0f; lastLookupFcRoll = 0f
            interpDeltaMs = 0f
            return
        }

        // If targetTs is slightly ahead of latest gyro sample (≤6ms), spin-wait up to 5ms
        val MAX_AHEAD_NS = 6_000_000L
        val MAX_WAIT_NS = 5_000_000L
        if (allowGyroWait && targetTimeNs > newestTs && targetTimeNs - newestTs <= MAX_AHEAD_NS) {
            val waitStartNs = System.nanoTime()
            while (targetTimeNs > latestGyroTimestampNs && System.nanoTime() - waitStartNs < MAX_WAIT_NS) {
                Thread.yield()
            }
        }

        // Update interpDeltaMs for debug (positive = gyro is newer than target)
        interpDeltaMs = (latestGyroTimestampNs - targetTimeNs) / 1_000_000.0f

        // Search for two samples bracketing targetTimeNs (no clamping - use actual timestamps)
        var idx1 = -1
        var idx2 = -1

        for (i in 0 until searchCount) {
            val idx = (head - i + GYRO_RING_SIZE) % GYRO_RING_SIZE
            val ts = gyroTs[idx]
            if (ts == 0L) continue
            if (ts <= targetTimeNs) {
                idx2 = idx
                for (j in (i + 1) until searchCount) {
                    val jdx = (head - j + GYRO_RING_SIZE) % GYRO_RING_SIZE
                    if (gyroTs[jdx] != 0L) { idx1 = jdx; break }
                }
                if (idx1 == -1) idx1 = idx2
                break
            }
        }

        // Fallback: target before all samples → use oldest two
        if (idx2 == -1) {
            var oldest = -1
            var secondOldest = -1
            for (i in (searchCount - 1) downTo 0) {
                val idx = (head - i + GYRO_RING_SIZE) % GYRO_RING_SIZE
                if (gyroTs[idx] != 0L) {
                    if (oldest == -1) oldest = idx
                    else if (secondOldest == -1) { secondOldest = idx; break }
                }
            }
            idx2 = oldest
            idx1 = if (secondOldest != -1) secondOldest else oldest
        }
        if (idx1 == -1) idx1 = idx2

        val ts1 = gyroTs[idx1]
        val ts2 = gyroTs[idx2]
        if (ts2 == ts1 || ts1 == 0L || ts2 == 0L) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            lastLookupFcPitch = 0f; lastLookupFcYaw = 0f; lastLookupFcRoll = 0f
            return
        }

        val t = ((targetTimeNs - ts1).toFloat() / (ts2 - ts1).toFloat()).coerceIn(0f, 1f)

        // Interpolate HIGH-PASS correction (gyroCorr = a - s) for shake cancellation.
        out[0] = gyroCorr[idx1 * 3] + (gyroCorr[idx2 * 3] - gyroCorr[idx1 * 3]) * t
        out[1] = gyroCorr[idx1 * 3 + 1] + (gyroCorr[idx2 * 3 + 1] - gyroCorr[idx1 * 3 + 1]) * t
        out[2] = gyroCorr[idx1 * 3 + 2] + (gyroCorr[idx2 * 3 + 2] - gyroCorr[idx1 * 3 + 2]) * t
        lastLookupFcPitch = ringFcPitch[idx1] + (ringFcPitch[idx2] - ringFcPitch[idx1]) * t
        lastLookupFcYaw = ringFcYaw[idx1] + (ringFcYaw[idx2] - ringFcYaw[idx1]) * t
        lastLookupFcRoll = ringFcRoll[idx1] + (ringFcRoll[idx2] - ringFcRoll[idx1]) * t
    }

    /**
     * Action Mode dedicated high-pass filter with heavy damping:
     * - Pitch & Yaw: fcMin = 0.16 Hz, fcMax = 1.15 Hz (opens only during fast pans > 25°/s)
     * - Roll: fc = 0.14 Hz (damps walking sway without horizon lock or drift)
     * Uses velocity-adaptive cutoff with 50 ms envelope, tanh smooth clamping.
     * Reads from gyroCorr ring (which stores Limiter v2 soft-knee outputs when v2 is ON,
     * or raw high-pass when v2 is OFF) and interpolates at target timestamp.
     */
    private fun correctionAtActionMode(targetTimeNs: Long, out: FloatArray, allowGyroWait: Boolean = true) {
        val head = gyroHead
        if (head < 0) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            return
        }

        val sampleCount = gyroSampleCount
        if (sampleCount < 2) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            return
        }

        val searchCount = minOf(sampleCount, GYRO_RING_SIZE)
        
        // If targetTs is slightly ahead of latest gyro sample (≤6ms), spin-wait up to 5ms
        val MAX_AHEAD_NS = 6_000_000L
        val MAX_WAIT_NS = 5_000_000L
        var newestTs = 0L
        for (i in 0 until searchCount) {
            val idx = (head - i + GYRO_RING_SIZE) % GYRO_RING_SIZE
            val ts = gyroTs[idx]
            if (ts != 0L && ts > newestTs) newestTs = ts
        }
        if (allowGyroWait && targetTimeNs > newestTs && targetTimeNs - newestTs <= MAX_AHEAD_NS) {
            val waitStartNs = System.nanoTime()
            while (targetTimeNs > latestGyroTimestampNs && System.nanoTime() - waitStartNs < MAX_WAIT_NS) {
                Thread.yield()
            }
        }

        // Search for two samples bracketing targetTimeNs
        var idx1 = -1
        var idx2 = -1
        for (i in 0 until searchCount) {
            val idx = (head - i + GYRO_RING_SIZE) % GYRO_RING_SIZE
            val ts = gyroTs[idx]
            if (ts == 0L) continue
            if (ts <= targetTimeNs) {
                idx2 = idx
                for (j in (i + 1) until searchCount) {
                    val jdx = (head - j + GYRO_RING_SIZE) % GYRO_RING_SIZE
                    if (gyroTs[jdx] != 0L) { idx1 = jdx; break }
                }
                if (idx1 == -1) idx1 = idx2
                break
            }
        }

        // Fallback: target before all samples → use oldest two
        if (idx2 == -1) {
            var oldest = -1
            var secondOldest = -1
            for (i in (searchCount - 1) downTo 0) {
                val idx = (head - i + GYRO_RING_SIZE) % GYRO_RING_SIZE
                if (gyroTs[idx] != 0L) {
                    if (oldest == -1) oldest = idx
                    else if (secondOldest == -1) { secondOldest = idx; break }
                }
            }
            idx2 = oldest
            idx1 = if (secondOldest != -1) secondOldest else oldest
        }
        if (idx1 == -1) idx1 = idx2

        val ts1 = gyroTs[idx1]
        val ts2 = gyroTs[idx2]
        if (ts2 == ts1 || ts1 == 0L || ts2 == 0L) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            return
        }

        val t = ((targetTimeNs - ts1).toFloat() / (ts2 - ts1).toFloat()).coerceIn(0f, 1f)

        // Interpolate the high-pass correction from the ring buffer
        // Note: gyroCorr already contains Limiter v2 soft-knee outputs when v2 is ON
        out[0] = gyroCorr[idx1 * 3] + (gyroCorr[idx2 * 3] - gyroCorr[idx1 * 3]) * t
        out[1] = gyroCorr[idx1 * 3 + 1] + (gyroCorr[idx2 * 3 + 1] - gyroCorr[idx1 * 3 + 1]) * t
        out[2] = gyroCorr[idx1 * 3 + 2] + (gyroCorr[idx2 * 3 + 2] - gyroCorr[idx1 * 3 + 2]) * t
        
        // The actual fc adaptation happens in onGyroData where gyroCorr is computed
        // with ACTION_FC_MIN_HZ, ACTION_FC_MAX_HZ for pitch/yaw and ACTION_ROLL_FC_HZ for roll
    }

    /**
     * Returns the raw integrated angles (aPitch, aYaw, aRoll) at targetTimeNs by
     * interpolating the gyro ring buffer. These are the trapezoidal integrals of the
     * noise-suppressed gyro signal, WITHOUT high-pass filtering or Limiter v2.
     * Used for per-strip rolling-shutter delta computation.
     */
    private fun rawIntegratedAt(targetTimeNs: Long, out: FloatArray) {
        val head = gyroHead
        if (head < 0) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            return
        }

        val sampleCount = gyroSampleCount
        if (sampleCount < 2) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            return
        }

        val searchCount = minOf(sampleCount, GYRO_RING_SIZE)

        // Search for two samples bracketing targetTimeNs
        var idx1 = -1
        var idx2 = -1

        for (i in 0 until searchCount) {
            val idx = (head - i + GYRO_RING_SIZE) % GYRO_RING_SIZE
            val ts = gyroTs[idx]
            if (ts == 0L) continue
            if (ts <= targetTimeNs) {
                idx2 = idx
                for (j in (i + 1) until searchCount) {
                    val jdx = (head - j + GYRO_RING_SIZE) % GYRO_RING_SIZE
                    if (gyroTs[jdx] != 0L) { idx1 = jdx; break }
                }
                if (idx1 == -1) idx1 = idx2
                break
            }
        }

        // Fallback: target before all samples → use oldest two
        if (idx2 == -1) {
            var oldest = -1
            var secondOldest = -1
            for (i in (searchCount - 1) downTo 0) {
                val idx = (head - i + GYRO_RING_SIZE) % GYRO_RING_SIZE
                if (gyroTs[idx] != 0L) {
                    if (oldest == -1) oldest = idx
                    else if (secondOldest == -1) { secondOldest = idx; break }
                }
            }
            idx2 = oldest
            idx1 = if (secondOldest != -1) secondOldest else oldest
        }
        if (idx1 == -1) idx1 = idx2

        val ts1 = gyroTs[idx1]
        val ts2 = gyroTs[idx2]
        if (ts2 == ts1 || ts1 == 0L || ts2 == 0L) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            return
        }

        val t = ((targetTimeNs - ts1).toFloat() / (ts2 - ts1).toFloat()).coerceIn(0f, 1f)

        // Interpolate raw integrated angles (aPitch, aYaw, aRoll)
        out[0] = aPitch[idx1] + (aPitch[idx2] - aPitch[idx1]) * t
        out[1] = aYaw[idx1]   + (aYaw[idx2]   - aYaw[idx1])   * t
        out[2] = aRoll[idx1]  + (aRoll[idx2]  - aRoll[idx1])  * t
    }

    /**
     * Returns the raw integrated angles (aPitch, aYaw, aRoll) at targetTimeNs by
     * sampling multiple points in a ~12 ms boxcar window around the timestamp and
     * averaging them. This smooths high-frequency gyro micro-vibrations that would
     * otherwise create water-ripple artifacts across rolling-shutter strips.
     *
     * @param targetTimeNs  Center timestamp for the boxcar window.
     * @param out           Output array of 3 floats (pitch, yaw, roll).
     * @param windowNs      Boxcar window half-width in nanoseconds (default 6 ms → 12 ms total).
     */
    private fun rawIntegratedAtSmoothed(
        targetTimeNs: Long,
        out: FloatArray,
        windowNs: Long = 6_000_000L
    ) {
        val head = gyroHead
        if (head < 0) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            return
        }

        val sampleCount = gyroSampleCount
        if (sampleCount < 2) {
            out[0] = 0f; out[1] = 0f; out[2] = 0f
            return
        }

        val searchCount = minOf(sampleCount, GYRO_RING_SIZE)
        val startNs = targetTimeNs - windowNs
        val endNs = targetTimeNs + windowNs

        var sumPitch = 0f
        var sumYaw = 0f
        var sumRoll = 0f
        var count = 0

        // Collect all samples within the window
        for (i in 0 until searchCount) {
            val idx = (head - i + GYRO_RING_SIZE) % GYRO_RING_SIZE
            val ts = gyroTs[idx]
            if (ts == 0L) continue
            if (ts in startNs..endNs) {
                sumPitch += aPitch[idx]
                sumYaw += aYaw[idx]
                sumRoll += aRoll[idx]
                count++
            }
        }

        if (count == 0) {
            // Fallback: single-point interpolation if no samples in window
            rawIntegratedAt(targetTimeNs, out)
            return
        }

        out[0] = sumPitch / count
        out[1] = sumYaw / count
        out[2] = sumRoll / count
    }

    private fun destroyEncoderEglSurface() {
        if (encoderEglSurface != EGL14.EGL_NO_SURFACE) {
            val display = EGL14.eglGetCurrentDisplay()
            if (display != EGL14.EGL_NO_DISPLAY) {
                EGL14.eglDestroySurface(display, encoderEglSurface)
            }
            encoderEglSurface = EGL14.EGL_NO_SURFACE
        }
    }

    /** Relative rotation between the sensor and the current display orientation. */
    private fun relativeRotationFor(sensorOrientation: Int): Int {
        val rel = (sensorOrientation - displayRotation + 360) % 360
        return when (rel) {
            90, 180, 270 -> rel
            else -> 0
        }
    }

    /**
     * Fills the row-boundary source positions and texture coordinates for one pass.
     * The strip axis follows sensorOrientation vs displayRotation so the rolling-shutter
     * gradient matches the physical readout direction in the displayed image.
     *
     *  rel 90  -> vertical strips, right (+1) to left (-1)
     *  rel 270 -> vertical strips, left (-1) to right (+1)
     *  rel 0   -> horizontal strips, top (+1) to bottom (-1)
     *  rel 180 -> horizontal strips, bottom (-1) to top (+1)
     */
    /**
     * Builds R = Rz(roll) * Rx(pitch) * Ry(yaw) with the sign convention that
     * matches the legacy matrix path for small angles:
     *  - positive yaw moves the center in -x (legacy tx = -crop*tan(yaw)/tanFx)
     *  - positive pitch moves the center in +y (legacy ty = +crop*tan(pitch)/tanFy)
     *  - positive roll matches Matrix.rotateM(rollDeg, 0, 0, 1)
     * Row-major 3x3 written at out[offset..offset+8].
     */
    private fun setPerspRotation(
        out: FloatArray,
        offset: Int,
        yaw: Float,
        pitch: Float,
        roll: Float
    ) {
        val cy = cos(yaw)
        val sy = sin(yaw)
        val cp = cos(pitch)
        val sp = sin(pitch)
        val cr = cos(roll)
        val sr = sin(roll)
        out[offset + 0] = cr * cy - sr * sp * sy
        out[offset + 1] = -sr * cp
        out[offset + 2] = -cr * sy - sr * sp * cy
        out[offset + 3] = sr * cy + cr * sp * sy
        out[offset + 4] = cr * cp
        out[offset + 5] = -sr * sy + cr * sp * cy
        out[offset + 6] = cp * sy
        out[offset + 7] = -sp
        out[offset + 8] = cp * cy
    }

    private fun perspGuardPasses(
        k: Float,
        yaw: Float,
        pitch: Float,
        roll: Float,
        magnification: Float,
        tanX: Float,
        tanY: Float
    ): Boolean {
        setPerspRotation(perspGuardRot, 0, yaw * k, pitch * k, roll)
        val r = perspGuardRot
        val invMag = 1f / magnification
        var idx = 0
        while (idx < perspGuardPoints.size) {
            val px = perspGuardPoints[idx]
            val py = perspGuardPoints[idx + 1]
            val dx = px * tanX * invMag
            val dy = py * tanY * invMag
            val dz = 1f
            val sx = r[0] * dx + r[3] * dy + r[6] * dz
            val sy = r[1] * dx + r[4] * dy + r[7] * dz
            val sz = r[2] * dx + r[5] * dy + r[8] * dz
            if (sz <= 1e-6f) return false
            val xs = (sx / sz) / tanX
            val ys = (sy / sz) / tanY
            if (abs(xs) > 1f || abs(ys) > 1f) return false
            idx += 2
        }
        return true
    }

    private fun computePerspGuardScaleK(
        yaw: Float,
        pitch: Float,
        roll: Float,
        magnification: Float,
        tanX: Float,
        tanY: Float
    ): Float {
        if (perspGuardPasses(1f, yaw, pitch, roll, magnification, tanX, tanY)) return 1f
        if (!perspGuardPasses(0f, yaw, pitch, roll, magnification, tanX, tanY)) return 0f
        var lo = 0f
        var hi = 1f
        repeat(12) {
            val mid = (lo + hi) * 0.5f
            if (perspGuardPasses(mid, yaw, pitch, roll, magnification, tanX, tanY)) {
                lo = mid
            } else {
                hi = mid
            }
        }
        return lo
    }

    private fun finalizePerspectiveMeshState(state: PerspectiveMeshState, debug: EisFrameDebug) {
        val mag = state.magnification
        val tanX = tan(state.halfFovX.toDouble()).toFloat()
        val tanY = tan(state.halfFovY.toDouble()).toFloat()
        var minK = 1f
        for (i in 0 until EIS_ROW_MATRIX_COUNT) {
            val rawYaw = state.yaw[i]
            val rawPitch = state.pitch[i]
            val k = computePerspGuardScaleK(rawYaw, rawPitch, state.rollRad, mag, tanX, tanY)
            state.yaw[i] = rawYaw * k
            state.pitch[i] = rawPitch * k
            if (k < minK) minK = k
        }
        state.guardScaleK = minK
        debug.guardScaleK = minK

        val rot = perspGuardRot
        var maxErr = 0f
        var centerBoundaryNx = 0f
        var centerBoundaryNy = 0f
        val centerIdx = EIS_ROW_STRIPS / 2
        for (i in 0 until EIS_ROW_MATRIX_COUNT) {
            setPerspRotation(rot, 0, state.yaw[i], state.pitch[i], state.rollRad)
            // R * (0,0,1) is the third column.
            val wx = rot[2]
            val wy = rot[5]
            val wz = rot[8]
            val nx = mag * (wx / wz) / tanX
            val ny = mag * (wy / wz) / tanY
            if (i == centerIdx) {
                centerBoundaryNx = nx
                centerBoundaryNy = ny
            }
            val dx = nx - state.legacyTx[i]
            val dy = ny - state.legacyTy[i]
            val d = sqrt(dx * dx + dy * dy)
            if (d > maxErr) maxErr = d
        }
        state.centerErrNdc = maxErr

        setPerspRotation(rot, 0, state.yaw[centerIdx], state.pitch[centerIdx], state.rollRad)
        val rayX = tanX
        val rayY = tanY
        val kwx = rot[0] * rayX + rot[1] * rayY + rot[2]
        val kwy = rot[3] * rayX + rot[4] * rayY + rot[5]
        val kwz = rot[6] * rayX + rot[7] * rayY + rot[8]
        val cornerNx = mag * (kwx / kwz) / tanX
        val cornerNy = mag * (kwy / kwz) / tanY
        val cornerDispX = cornerNx - mag
        val cornerDispY = cornerNy - mag
        val extraX = cornerDispX - centerBoundaryNx
        val extraY = cornerDispY - centerBoundaryNy
        state.cornerExtraNdc = sqrt(extraX * extraX + extraY * extraY)
        state.valid = true
    }

    private fun buildPerspectiveMesh(
        relRotation: Int,
        mvp: FloatArray,
        state: PerspectiveMeshState
    ) {
        vertexBuffer.clear()
        transformedVertexBuffer.clear()
        texCoordBuffer.clear()
        val rows = EIS_ROW_STRIPS
        val segs = EIS_MESH_SEGMENTS
        val vertical = relRotation == 90 || relRotation == 270
        // The bound texture is optically cropped (wideIsp on Wide / ultraScale on Ultra),
        // so its physical half-FOV is narrower by opticalScale. Projecting gyro rotation
        // with this cropped FOV keeps angular stabilization 1:1 at every zoom level instead
        // of shrinking correction by opticalScale above the 2.5x/3x ISP bins.
        val opticalScale = state.opticalScale.coerceAtLeast(1f)
        val tanX = tan(state.halfFovX.toDouble()).toFloat() / opticalScale
        val tanY = tan(state.halfFovY.toDouble()).toFloat() / opticalScale
        val mag = state.meshMagnification
        val rot = perspRowRot
        for (i in 0 until EIS_ROW_MATRIX_COUNT) {
            setPerspRotation(rot, i * 9, state.yaw[i], state.pitch[i], state.rollRad)
        }
        val m0 = mvp[0]
        val m1 = mvp[1]
        val m4 = mvp[4]
        val m5 = mvp[5]
        val m12 = mvp[12]
        val m13 = mvp[13]

        fun emit(boundary: Int, seg: Int) {
            val ti = boundary.toFloat() / rows.toFloat()
            val tj = seg.toFloat() / segs.toFloat()
            val sx: Float
            val sy: Float
            val u: Float
            val v: Float
            if (vertical) {
                val x = when (relRotation) {
                    90 -> 1.0f - 2.0f * ti
                    else -> -1.0f + 2.0f * ti
                }
                val eta = -1.0f + 2.0f * tj
                sx = x
                sy = eta
                u = (x + 1.0f) * 0.5f
                v = (eta + 1.0f) * 0.5f
            } else {
                val xi = -1.0f + 2.0f * tj
                val y = when (relRotation) {
                    0 -> 1.0f - 2.0f * ti
                    else -> -1.0f + 2.0f * ti
                }
                sx = xi
                sy = y
                u = (xi + 1.0f) * 0.5f
                v = (y + 1.0f) * 0.5f
            }
            vertexBuffer.put(sx)
            vertexBuffer.put(sy)
            texCoordBuffer.put(u)
            texCoordBuffer.put(v)

            val rx = sx * tanX
            val ry = sy * tanY
            val o = boundary * 9
            val wx = rot[o] * rx + rot[o + 1] * ry + rot[o + 2]
            val wy = rot[o + 3] * rx + rot[o + 4] * ry + rot[o + 5]
            val wz = rot[o + 6] * rx + rot[o + 7] * ry + rot[o + 8]
            val nx = mag * (wx / wz) / tanX
            val ny = mag * (wy / wz) / tanY
            transformedVertexBuffer.put(m0 * nx + m4 * ny + m12)
            transformedVertexBuffer.put(m1 * nx + m5 * ny + m13)
        }

        for (i in 0 until rows) {
            for (j in 0 until segs) {
                emit(i, j)
                emit(i + 1, j)
                emit(i, j + 1)
                emit(i + 1, j)
                emit(i + 1, j + 1)
                emit(i, j + 1)
            }
        }
        vertexBuffer.position(0)
        transformedVertexBuffer.position(0)
        texCoordBuffer.position(0)
    }

    private fun buildRowMesh(relRotation: Int, rowStrips: Int = EIS_ROW_STRIPS) {
        vertexBuffer.clear()
        texCoordBuffer.clear()
        val vertical = relRotation == 90 || relRotation == 270
        for (i in 0..rowStrips) {
            val t = i.toFloat() / rowStrips.toFloat()
            if (vertical) {
                val x = when (relRotation) {
                    90 -> 1.0f - 2.0f * t    // right -> left
                    else -> -1.0f + 2.0f * t // left -> right
                }
                val u = (x + 1.0f) * 0.5f
                vertexBuffer.put(x); vertexBuffer.put(-1.0f)
                vertexBuffer.put(x); vertexBuffer.put(1.0f)
                texCoordBuffer.put(u); texCoordBuffer.put(0.0f)
                texCoordBuffer.put(u); texCoordBuffer.put(1.0f)
            } else {
                val y = when (relRotation) {
                    0 -> 1.0f - 2.0f * t     // top -> bottom
                    else -> -1.0f + 2.0f * t  // bottom -> top
                }
                val v = (y + 1.0f) * 0.5f
                vertexBuffer.put(-1.0f); vertexBuffer.put(y)
                vertexBuffer.put(1.0f); vertexBuffer.put(y)
                texCoordBuffer.put(0.0f); texCoordBuffer.put(v)
                texCoordBuffer.put(1.0f); texCoordBuffer.put(v)
            }
        }
        vertexBuffer.position(0)
        texCoordBuffer.position(0)
    }

    /**
     * Builds per-strip transformed clip-space vertices for one pass. Each strip boundary
     * uses its own EIS matrix, so the per-strip rolling-shutter correction is baked into
     * the vertex positions (GLES2-safe). Source positions come from [buildRowMesh].
     */
    private fun buildRowTransformedVertices(
        mvp: FloatArray,
        rows: Array<FloatArray>,
        rowMatrixCount: Int = EIS_ROW_MATRIX_COUNT
    ) {
        transformedVertexBuffer.position(0)
        vertexBuffer.position(0)
        for (i in 0 until rowMatrixCount) {
            val row = rows[i]
            Matrix.multiplyMM(rowCombinedMatrix, 0, mvp, 0, row, 0)
            for (v in 0..1) {
                val sx = vertexBuffer.get()
                val sy = vertexBuffer.get()
                rowPointIn[0] = sx
                rowPointIn[1] = sy
                rowPointIn[2] = 0.0f
                rowPointIn[3] = 1.0f
                Matrix.multiplyMV(rowPointOut, 0, rowCombinedMatrix, 0, rowPointIn, 0)
                transformedVertexBuffer.put(rowPointOut[0])
                transformedVertexBuffer.put(rowPointOut[1])
            }
        }
        transformedVertexBuffer.position(0)
        vertexBuffer.position(0)
    }

    private fun bindMeshAttributes() {
        vertexBuffer.position(0)
        GLES20.glEnableVertexAttribArray(aSourcePosHandle)
        GLES20.glVertexAttribPointer(aSourcePosHandle, 2, GLES20.GL_FLOAT, false, 0, vertexBuffer)

        transformedVertexBuffer.position(0)
        GLES20.glEnableVertexAttribArray(aPositionHandle)
        GLES20.glVertexAttribPointer(aPositionHandle, 2, GLES20.GL_FLOAT, false, 0, transformedVertexBuffer)

        texCoordBuffer.position(0)
        GLES20.glEnableVertexAttribArray(aTexCoordHandle)
        GLES20.glVertexAttribPointer(aTexCoordHandle, 2, GLES20.GL_FLOAT, false, 0, texCoordBuffer)
    }

    private fun drawUnifiedQuad(
        mvpMatrix: FloatArray,
        wideScale: Float,
        wideOffsetX: Float,
        wideOffsetY: Float,
        ultraScale: Float,
        ultraOffsetX: Float,
        ultraOffsetY: Float,
        ultraMix: Float,
        useActionEis: Boolean = false
    ) {
        GLES20.glUseProgram(programId)

        GLES20.glActiveTexture(GLES20.GL_TEXTURE0)
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, texWide)
        GLES20.glUniform1i(uWideTexHandle, 0)

        GLES20.glActiveTexture(GLES20.GL_TEXTURE1)
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, texUltra)
        GLES20.glUniform1i(uUltraTexHandle, 1)

        GLES20.glUniformMatrix4fv(uWideTexMatrixHandle, 1, false, stMatrixWide, 0)
        GLES20.glUniformMatrix4fv(uUltraTexMatrixHandle, 1, false, stMatrixUltra, 0)

        val wideAlpha = (1.0f - ultraMix).coerceIn(0.0f, 1.0f)
        val normalPerspAllowed = isEisEffectivelyEnabled && !isActionModeEnabled &&
            !actionModePendingExitToWide && !isCalibrationMode &&
            rsV2Enabled
        val normalRowStrips = if (rsV2Enabled) EIS_ROW_STRIPS else LEGACY_EIS_ROW_STRIPS
        val normalRowMatrixCount = normalRowStrips + 1
        val normalRowVertexCount = normalRowMatrixCount * 2
        val relRotationUltra = relativeRotationFor(ultraSensorOrientation)
        val relRotationWide = relativeRotationFor(wideSensorOrientation)

        // Pass 1: Render full-screen texUltra base layer when visible
        if (ultraMix > 0.001f) {
            // In Action Mode recording: use dedicated Action Mode EIS matrices
            // In Action Mode preview: use identity (unstabilized 1.3x crop)
            // In Normal Mode: per-vertex perspective-correct EIS mesh
            val useActionRows = useActionEis && isActionModeEnabled
            val usePerspUltra = normalPerspAllowed && perspUltra.valid
            var ultraDrawMode = GLES20.GL_TRIANGLE_STRIP
            var ultraDrawCount: Int
            if (usePerspUltra) {
                buildPerspectiveMesh(relRotationUltra, mvpMatrix, perspUltra)
                bindMeshAttributes()
                ultraDrawMode = GLES20.GL_TRIANGLES
                ultraDrawCount = EIS_MESH_VERTEX_COUNT
            } else {
                val ultraRowStrips = if (useActionRows) EIS_ROW_STRIPS else normalRowStrips
                val ultraRowMatrixCount = ultraRowStrips + 1
                ultraDrawCount = ultraRowMatrixCount * 2
                val ultraRows = when {
                    useActionRows -> actionEisRowMatricesUltra
                    isActionModeEnabled && !useActionEis -> eisRowIdentity  // Preview: unstabilized
                    isEisEffectivelyEnabled -> eisRowMatricesUltra
                    else -> eisRowIdentity
                }
                buildRowMesh(relRotationUltra, ultraRowStrips)
                buildRowTransformedVertices(mvpMatrix, ultraRows, ultraRowMatrixCount)
                bindMeshAttributes()
            }

            GLES20.glDisable(GLES20.GL_BLEND)
            GLES20.glUniform1i(uRenderModeHandle, 0)
            // In Action Mode preview: use 1.3x static crop (unstabilized)
            // In Action Mode encoder: use 1.0x (full sensor, EIS applies 1.3x crop + stabilization)
            // In Normal Mode: use computed ultraScale
            val effectiveUltraScale = if (isActionModeEnabled && !useActionEis) {
                ACTION_MODE_CROP_SCALE  // 1.30f static crop for preview
            } else {
                ultraScale
            }
            GLES20.glUniform1f(uUltraScaleHandle, effectiveUltraScale)
            GLES20.glUniform2f(uUltraOffsetHandle, ultraOffsetX, ultraOffsetY)
            GLES20.glUniform1f(uWideAlphaHandle, 1.0f)
            GLES20.glUniform1f(uEdgeFeatherHandle, 0.0f)
            GLES20.glDrawArrays(ultraDrawMode, 0, ultraDrawCount)
        }

        // Pass 2: Render proportional matrix-scaled texWide on top with intact [0.0, 1.0] UVs
        if (wideAlpha > 0.001f) {
            if (ultraMix > 0.001f) {
                GLES20.glEnable(GLES20.GL_BLEND)
                GLES20.glBlendFunc(GLES20.GL_SRC_ALPHA, GLES20.GL_ONE_MINUS_SRC_ALPHA)
            } else {
                GLES20.glDisable(GLES20.GL_BLEND)
            }

            val usePerspWide = normalPerspAllowed && perspWide.valid
            var wideDrawMode = GLES20.GL_TRIANGLE_STRIP
            var wideDrawCount: Int
            if (usePerspWide) {
                // Magnification already contains wideScale (postEis vertex zoom), so
                // apply the outer MVP without the legacy zoom matrix.
                buildPerspectiveMesh(relRotationWide, mvpMatrix, perspWide)
                bindMeshAttributes()
                wideDrawMode = GLES20.GL_TRIANGLES
                wideDrawCount = EIS_MESH_VERTEX_COUNT
            } else {
                if (abs(wideOffsetX) > 1e-5f || abs(wideOffsetY) > 1e-5f) {
                    Matrix.setIdentityM(wideOffsetMatrix, 0)
                    Matrix.translateM(wideOffsetMatrix, 0, wideOffsetX / wideScale, wideOffsetY / wideScale, 0.0f)
                    Matrix.multiplyMM(wideOffsetBaseMvp, 0, mvpMatrix, 0, wideOffsetMatrix, 0)
                } else {
                    System.arraycopy(mvpMatrix, 0, wideOffsetBaseMvp, 0, 16)
                }
                Matrix.setIdentityM(zoomMatrix, 0)
                Matrix.scaleM(zoomMatrix, 0, wideScale, wideScale, 1.0f)
                Matrix.multiplyMM(finalMvpWide, 0, zoomMatrix, 0, wideOffsetBaseMvp, 0)

                val wideRows = if (isEisEffectivelyEnabled) eisRowMatricesWide else eisRowIdentity
                buildRowMesh(relRotationWide, normalRowStrips)
                buildRowTransformedVertices(finalMvpWide, wideRows, normalRowMatrixCount)
                bindMeshAttributes()
                wideDrawCount = normalRowVertexCount
            }

            GLES20.glUniform1i(uRenderModeHandle, 1)
            GLES20.glUniform1f(uWideAlphaHandle, wideAlpha)
            GLES20.glUniform1f(
                uEdgeFeatherHandle,
                if (wideScale < 0.999f && !isCalibrationMode) 1.0f else 0.0f
            )
            GLES20.glDrawArrays(wideDrawMode, 0, wideDrawCount)
            GLES20.glDisable(GLES20.GL_BLEND)
        }

        GLES20.glDisableVertexAttribArray(aPositionHandle)
        GLES20.glDisableVertexAttribArray(aSourcePosHandle)
        GLES20.glDisableVertexAttribArray(aTexCoordHandle)
        GLES20.glActiveTexture(GLES20.GL_TEXTURE1)
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, 0)
        GLES20.glActiveTexture(GLES20.GL_TEXTURE0)
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, 0)
    }

    private fun updateAspectMatrices() {
        computeAspectMatrix(wideSensorOrientation, wideAspectMatrix)
        computeAspectMatrix(ultraSensorOrientation, ultraAspectMatrix)
    }

    private fun computeAspectMatrix(sensorOrientation: Int, outMatrix: FloatArray) {
        Matrix.setIdentityM(outMatrix, 0)
        if (viewWidth <= 0 || viewHeight <= 0) return

        val isSwapped = sensorOrientation == 90 || sensorOrientation == 270
        val contentWidth = if (isSwapped) currentStreamSize.height else currentStreamSize.width
        val contentHeight = if (isSwapped) currentStreamSize.width else currentStreamSize.height
        if (contentWidth <= 0 || contentHeight <= 0) return

        val viewAspect = viewWidth.toFloat() / viewHeight.toFloat()
        val contentAspect = contentWidth.toFloat() / contentHeight.toFloat()

        val scaleX: Float
        val scaleY: Float
        if (viewAspect < contentAspect) {
            scaleX = contentAspect / viewAspect
            scaleY = 1.0f
        } else {
            scaleX = 1.0f
            scaleY = viewAspect / contentAspect
        }
        Matrix.scaleM(outMatrix, 0, scaleX, scaleY, 1.0f)
    }

    private fun resolveRecordableEglConfig(): EGLConfig? {
        val display = EGL14.eglGetCurrentDisplay()
        if (display == EGL14.EGL_NO_DISPLAY) return null

        val attribList = intArrayOf(
            EGL14.EGL_RED_SIZE, 8,
            EGL14.EGL_GREEN_SIZE, 8,
            EGL14.EGL_BLUE_SIZE, 8,
            EGL14.EGL_ALPHA_SIZE, 8,
            EGL14.EGL_DEPTH_SIZE, 0,
            EGL14.EGL_STENCIL_SIZE, 0,
            EGL14.EGL_SAMPLE_BUFFERS, 0,
            EGL14.EGL_SAMPLES, 0,
            EGL14.EGL_RENDERABLE_TYPE, EGL14.EGL_OPENGL_ES2_BIT,
            EGL_RECORDABLE_ANDROID, 1,
            EGL14.EGL_NONE
        )
        val configs = arrayOfNulls<EGLConfig>(1)
        val numConfigs = IntArray(1)
        if (!EGL14.eglChooseConfig(display, attribList, 0, configs, 0, configs.size, numConfigs, 0) ||
            numConfigs[0] <= 0
        ) {
            return null
        }
        return configs[0]
    }

    class RecordableEglConfigChooser : GLSurfaceView.EGLConfigChooser {
        override fun chooseConfig(egl: EGL10, display: KhronosEglDisplay): KhronosEglConfig {
            val attribs = intArrayOf(
                EGL10.EGL_RED_SIZE, 8,
                EGL10.EGL_GREEN_SIZE, 8,
                EGL10.EGL_BLUE_SIZE, 8,
                EGL10.EGL_ALPHA_SIZE, 8,
                EGL10.EGL_DEPTH_SIZE, 0,
                EGL10.EGL_STENCIL_SIZE, 0,
                EGL10.EGL_SAMPLE_BUFFERS, 0,
                EGL10.EGL_SAMPLES, 0,
                EGL10.EGL_RENDERABLE_TYPE, 4, // EGL_OPENGL_ES2_BIT
                EGL_RECORDABLE_ANDROID, 1,
                EGL10.EGL_NONE
            )
            val configs = arrayOfNulls<KhronosEglConfig>(1)
            val numConfig = IntArray(1)
            if (egl.eglChooseConfig(display, attribs, configs, 1, numConfig) && numConfig[0] > 0) {
                return configs[0]!!
            }

            val fallbackAttribs = intArrayOf(
                EGL10.EGL_RED_SIZE, 8,
                EGL10.EGL_GREEN_SIZE, 8,
                EGL10.EGL_BLUE_SIZE, 8,
                EGL10.EGL_ALPHA_SIZE, 8,
                EGL10.EGL_DEPTH_SIZE, 0,
                EGL10.EGL_STENCIL_SIZE, 0,
                EGL10.EGL_SAMPLE_BUFFERS, 0,
                EGL10.EGL_SAMPLES, 0,
                EGL10.EGL_RENDERABLE_TYPE, 4,
                EGL10.EGL_NONE
            )
            require(egl.eglChooseConfig(display, fallbackAttribs, configs, 1, numConfig) && numConfig[0] > 0) {
                "No suitable ES2 EGLConfig found"
            }
            return configs[0]!!
        }
    }

    private fun createExternalOesTexture(): Int {
        val textures = IntArray(1)
        GLES20.glGenTextures(1, textures, 0)
        val texId = textures[0]
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, texId)
        GLES20.glTexParameteri(
            GLES11Ext.GL_TEXTURE_EXTERNAL_OES,
            GLES20.GL_TEXTURE_MIN_FILTER,
            GLES20.GL_LINEAR
        )
        GLES20.glTexParameteri(
            GLES11Ext.GL_TEXTURE_EXTERNAL_OES,
            GLES20.GL_TEXTURE_MAG_FILTER,
            GLES20.GL_LINEAR
        )
        GLES20.glTexParameteri(
            GLES11Ext.GL_TEXTURE_EXTERNAL_OES,
            GLES20.GL_TEXTURE_WRAP_S,
            GLES20.GL_CLAMP_TO_EDGE
        )
        GLES20.glTexParameteri(
            GLES11Ext.GL_TEXTURE_EXTERNAL_OES,
            GLES20.GL_TEXTURE_WRAP_T,
            GLES20.GL_CLAMP_TO_EDGE
        )
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, 0)
        return texId
    }

    private fun createProgram(vertexSource: String, fragmentSource: String): Int {
        val vertexShader = compileShader(GLES20.GL_VERTEX_SHADER, vertexSource)
        val fragmentShader = compileShader(GLES20.GL_FRAGMENT_SHADER, fragmentSource)
        val program = GLES20.glCreateProgram()
        GLES20.glAttachShader(program, vertexShader)
        GLES20.glAttachShader(program, fragmentShader)
        GLES20.glLinkProgram(program)
        val linkStatus = IntArray(1)
        GLES20.glGetProgramiv(program, GLES20.GL_LINK_STATUS, linkStatus, 0)
        if (linkStatus[0] == 0) {
            val error = GLES20.glGetProgramInfoLog(program)
            GLES20.glDeleteProgram(program)
            throw RuntimeException("Could not link GL program: $error")
        }
        GLES20.glDeleteShader(vertexShader)
        GLES20.glDeleteShader(fragmentShader)
        return program
    }

    private fun compileShader(type: Int, source: String): Int {
        val shader = GLES20.glCreateShader(type)
        GLES20.glShaderSource(shader, source)
        GLES20.glCompileShader(shader)
        val compiled = IntArray(1)
        GLES20.glGetShaderiv(shader, GLES20.GL_COMPILE_STATUS, compiled, 0)
        if (compiled[0] == 0) {
            val error = GLES20.glGetShaderInfoLog(shader)
            GLES20.glDeleteShader(shader)
            throw RuntimeException("Could not compile shader $type: $error")
        }
        return shader
    }

    companion object {
        const val TAG = "SmoothGlRenderer"
        // Flip to false to silence the lightweight ZOOMANIM verification trace.
        const val ENABLE_ZOOM_ANIM_LOG = true
        const val ZOOM_ANIM_LOG_TAG = "ZOOMANIM"
        private const val ZOOM_TARGET_ECHO_EPSILON = 0.005f
        const val FLOAT_SIZE_BYTES = 4
        const val EGL_RECORDABLE_ANDROID = 0x3142
        const val MIN_ZOOM = 0.6f
        const val MAX_PHOTO_ZOOM = 5.0f
        const val MAX_VIDEO_ZOOM = 10.0f
        const val DEFAULT_ZOOM = 1.1f
        // Action Mode keeps its own 1.0x outer zoom lock (crop is applied in EIS).
        private const val ACTION_MODE_OUTER_ZOOM = 1.0f

        const val MANUAL_SMOOTH_DURATION_SEC = 0.055f
        const val DEFAULT_PRESET_ZOOM_DURATION_SEC = 0.52f
        const val MIN_PRESET_ZOOM_DURATION_SEC = 0.10f
        const val MAX_PRESET_ZOOM_DURATION_SEC = 1.50f
        private const val MIN_SCALED_PRESET_DURATION_SEC = 0.08f
        private const val MAX_SCALED_PRESET_DURATION_SEC = 3.00f
        // Full linear zoom span (5.0x - 0.6x) used to normalize the DURATION slider for Photo Mode.
        private const val FULL_ZOOM_SPAN_PHOTO = 4.4f
        // Full linear zoom span (10.0x - 0.6x) for Video Mode DURATION slider normalization.
        private const val FULL_ZOOM_SPAN_VIDEO = 9.4f
        const val LENS_SWITCH_FADE_SEC = 0.16f
        const val LENS_SWITCH_IN_LEAD_ZOOM = 0.82f
        // Mode Foto: hanya lompatan preset yang benar-benar jauh yang memakai
        // pre-trigger scaling+crossfade. Perpindahan mepet atau
        // geseran pelan memulai crossfade tepat di batas 1.0x agar scaling
        // Wide tidak membeku.
        const val PHOTO_FAR_JUMP_LOG_THRESHOLD = 0.65f
        const val LOG_MIN_ZOOM = -0.5108256f  // ln(0.60)
        // tau=0.14s → smooth VCM micro-steps di jarak 0.5m–3m tanpa jitter parallax
        // deadband=0.015 diopter → abaikan langkah mikro motor fokus yang tidak terasa
        const val DIOPTER_EMA_TAU_SEC = 0.14f
        const val DIOPTER_DEADBAND = 0.015f
        const val FOCUS_RANGE_FALLBACK_SPAN = 0.20f
        const val ISP_ZOOM_RING_SIZE = 24
        const val ISP_ZOOM_OUT_HOLD_TIMEOUT_NS = 380_000_000L
        const val ZOOM_DIAG_INTERVAL_MS = 200L
        const val UI_ZOOM_NOTIFY_INTERVAL_NS = 50_000_000L
        const val RECORD_MIN_INTERVAL_30FPS_NS = 25_000_000L
        const val RECORD_STEP_30FPS_NS = 33_333_333L
        const val RECORD_MIN_INTERVAL_24FPS_NS = 35_000_000L
        const val RECORD_STEP_24FPS_NS = 41_666_667L
        const val RECORD_MAX_DRIFT_NS = 100_000_000L

        // EIS Constants
        const val EIS_CROP_SCALE_WIDE = 1.30f
        const val EIS_CROP_SCALE_ULTRA = 1.20f
        
        // Action Mode: fixed 22mm (1.375x) crop from 16mm Ultrawide sensor
        const val ACTION_MODE_FOCAL_MM = 22.0f
        const val ACTION_MODE_CROP_SCALE = 1.375f  // 22mm / 16mm = 1.375x
        
        // Adaptive filter normalization limits (radians)
        const val MAX_PITCH = 0.14f       // ~8°
        const val MAX_YAW = 0.16f         // ~9°
        
        // Lens half-FOVs by orientation (radians)
        //          When view is PORTRAIT (tall): long axis=vertical → halfFovLong=34.8° (0.6076), halfFovShort=21.4° (0.3728)
        //          When view is LANDSCAPE (wide): long axis=horizontal → halfFovLong=34.8° (0.6076), halfFovShort=21.4° (0.3728)
        //          Ultrawide PORTRAIT: halfFovLong=48.1° (0.8389), halfFovShort=32.0° (0.5594)
        //          Ultrawide LANDSCAPE: halfFovLong=48.1° (0.8389), halfFovShort=32.0° (0.5594)
        const val WIDE_HALF_FOV_LONG_RAD = 0.6076f
        const val WIDE_HALF_FOV_SHORT_RAD = 0.3728f
        const val ULTRA_HALF_FOV_LONG_RAD = 0.8389f
        const val ULTRA_HALF_FOV_SHORT_RAD = 0.5594f
        
        // Roll limit (same for both lenses) — v1 path only; Limiter v2 uses LIMITER_V2_ROLL_L
        const val MAX_ROLL_RAD = 0.055f  // ~3.15°

        // Normal (non-Action) Video Mode roll limit (same 0.0349 rad for both
        // lenses). Action Mode keeps LIMITER_V2_ROLL_L and
        // buildActionEisMatrixFromPose untouched.
        const val NORMAL_MAX_ROLL_ULTRA_RAD = 0.0349f
        const val NORMAL_MAX_ROLL_WIDE_RAD = 0.0349f
        const val NORMAL_ROLL_KNEE_FRACTION = 0.80f  // soft-knee over the last 20%

        // High-pass filter tau = 1.6s for handheld shake pass-through
        const val EIS_TAU_SEC = 1.6f
        const val EIS_VELOCITY_GAIN = 0f

        // Action Mode still reads a base fc scale. It is now a private constant; the
        // old Base fc slider was removed. Current effective value = 1.0.
        private const val ACTION_BASE_FC_SCALE = 1.0f

        // ------------------------------------------------------------------
        // Limiter v2.1 is the single normal-mode path (no toggle).
        // ------------------------------------------------------------------
        // Per-axis error limits L (radians). The error is clamped to ±1.4L and the
        // soft knee (k = 0.6L, w = 2(L-k)) saturates at L.
        // Normal-mode limits for the fixed crop-1.2 framing.
        const val LIMITER_V2_WIDE_YAW_L = 0.0380f
        const val LIMITER_V2_WIDE_PITCH_L = 0.0709f
        const val LIMITER_V2_ULTRA_YAW_L = 0.0517f
        const val LIMITER_V2_ULTRA_PITCH_L = 0.0783f
        // Action Mode keeps its exact previous limits.
        const val LIMITER_V21_WIDE_YAW_L = 0.0634f
        const val LIMITER_V21_WIDE_PITCH_L = 0.1393f
        const val LIMITER_V21_ULTRA_YAW_L = 0.058f
        const val LIMITER_V21_ULTRA_PITCH_L = 0.115f
        const val LIMITER_V2_ROLL_L = 0.0349f  // ~2.0°, replaces MAX_ROLL_RAD when v2 is ON

        // Per-lens/per-axis Manual cutoff defaults (Hz). Runtime sliders: 0.1–2.5,
        // remembered per lens and axis. All values are literal Hz (no multiplier).
        const val LIMITER_V2_FC_WIDE_YAW_DEFAULT = 0.80f
        const val LIMITER_V2_FC_WIDE_PITCH_DEFAULT = 0.63f
        const val LIMITER_V2_FC_WIDE_ROLL_DEFAULT = 2.00f
        const val LIMITER_V2_FC_ULTRA_YAW_DEFAULT = 0.92f
        const val LIMITER_V2_FC_ULTRA_PITCH_DEFAULT = 0.70f
        const val LIMITER_V2_FC_ULTRA_ROLL_DEFAULT = 2.00f

        // Otomatis (Auto) mode fixed effective cutoffs (Hz). These are applied
        // without touching the Manual saved values.
        const val AUTO_FC_WIDE_YAW_HZ = 1.50f
        const val AUTO_FC_WIDE_PITCH_HZ = 0.60f
        const val AUTO_FC_ULTRA_YAW_HZ = 1.00f
        const val AUTO_FC_ULTRA_PITCH_HZ = 0.60f
        const val AUTO_FC_ROLL_HZ = 0.80f
        const val AUTO_RS_FACTOR = 1.00f

        // Velocity-adaptive cutoff (Dynamic fc) is used by Action Mode only.
        const val DYNAMIC_FC_VELOCITY_THRESHOLD_LOW = 0.14f   // rad/s (~8°/s)
        const val DYNAMIC_FC_VELOCITY_THRESHOLD_HIGH = 0.75f  // rad/s (~43°/s)
        const val DYNAMIC_FC_MAX_HZ = 3.00f
        const val DYNAMIC_FC_ENV_TAU_SEC = 0.05f  // 50 ms low-pass envelope time constant

        // Action Mode EIS: dedicated heavy-damping 3-axis pure-gyroscope high-pass
        // Pitch & Yaw: fcMin=0.16 Hz, fcMax=1.15 Hz (only during fast pans > 25°/s)
        // Roll: fc=0.14 Hz (damps walking sway without horizon lock or drift)
        // Black-edge safety: max(|u|,|v|) <= 0.985f via tanh soft-knee + blackEdgeGuardScale
        // RS shear: linear only (dRollRs=0f) using 14.5 ms Ultrawide 1080p readout
        const val ACTION_FC_MIN_HZ = 0.16f
        const val ACTION_FC_MAX_HZ = 1.15f
        const val ACTION_ROLL_FC_HZ = 0.14f
        const val ACTION_DYNAMIC_FC_VELOCITY_THRESHOLD = 0.44f  // rad/s (~25°/s)
        // Safety margin for 4-corner black-edge protection (0.985 = 98.5% of half-screen)
        const val SAFE_EDGE_LIMIT = 0.985f
        // Action Mode black-edge margin (same as SAFE_EDGE_LIMIT)
        const val ACTION_BLACK_EDGE_MARGIN = SAFE_EDGE_LIMIT

        // CaptureResult timing ring. 10 s at 60 fps on both streams needs 1200
        // entries; 2048 leaves headroom for paused/GC bursts.
        const val CAPTURE_TIMING_RING_SIZE = 2048
        // Fallback matching only: report exact timestamp equality separately.
        const val CAPTURE_TIMING_MATCH_TOLERANCE_NS = 2_000_000L
        
        // Error hysteresis for adaptive filter
        const val EIS_ERROR_HYSTERESIS = 0.03f
        
        // Rolling shutter readout time offsets (ns)
        const val ROLLING_SHUTTER_OFFSET_WIDE_NS = 15_000_000L   // ~15ms
        const val ROLLING_SHUTTER_OFFSET_ULTRA_NS = 8_000_000L   // ~8ms

        // Mid-frame / rolling-shutter fallbacks used when capture timing is unavailable.
        // Realistic 1080p binned video readout durations (SENSOR_ROLLING_SHUTTER_SKEW not present on M2101K6G).
        // Wide (ID "0"): ~15.5 ms. Ultrawide (ID "4"/"21"): ~14.5 ms.
        const val ROLLING_SHUTTER_FALLBACK_WIDE_NS = 15_500_000L
        const val ROLLING_SHUTTER_FALLBACK_ULTRA_NS = 14_500_000L
        const val EIS_EXPOSURE_FALLBACK_NS = 10_000_000L

        // Horizontal or vertical strips used for per-strip rolling-shutter compensation.
        // The axis is chosen at draw time from sensorOrientation vs displayRotation.
        const val EIS_ROW_STRIPS = 24
        const val EIS_MESH_SEGMENTS = 8
        const val EIS_MESH_VERTS_PER_BOUNDARY = EIS_MESH_SEGMENTS + 1
        const val LEGACY_EIS_ROW_STRIPS = 10
        const val EIS_ROW_MATRIX_COUNT = EIS_ROW_STRIPS + 1
        // Grid rendered as triangles: each strip has EIS_MESH_SEGMENTS quads, and
        // each quad becomes 2 triangles (6 non-indexed vertices).
        const val EIS_MESH_VERTEX_COUNT = EIS_ROW_STRIPS * EIS_MESH_SEGMENTS * 6
        // Legacy matrix strip mesh uses 2 vertices per boundary. It always fits
        // inside the perspective grid buffer, so the buffers are sized once here.
        const val EIS_ROW_MESH_VERTEX_CAPACITY = EIS_MESH_VERTEX_COUNT
        // 2 floats (x,y position or u,v texcoord) per mesh vertex per buffer.
        const val EIS_ROW_MESH_FLOAT_COUNT = EIS_ROW_MESH_VERTEX_CAPACITY * 2

        // Per-lens rolling-shutter calibration factors (RS v2 defaults to 1.00; legacy 0.75/0.65).
        // Runtime debug sliders cover 0.00 … +2.50.
        const val WIDE_RS_FACTOR_DEFAULT = 1.00f
        const val ULTRA_RS_FACTOR_DEFAULT = 1.00f
        const val LEGACY_WIDE_RS_FACTOR_DEFAULT = 0.75f
        const val LEGACY_ULTRA_RS_FACTOR_DEFAULT = 0.65f
        const val RS_FACTOR_MIN = 0.0f
        const val RS_FACTOR_MAX = 2.5f

        // RS v2 displacement budget (fraction of half-FOV) — constant 0.08 per spec
        const val RS_BUDGET = 0.08f

        // Gyro lookup latency offset (tunable, default 0ms)
        const val GYRO_OFFSET_NS_DEFAULT = 0L
        
        // GyroPath constants
        const val GYRO_RING_SIZE = 1024

        const val VERTEX_SHADER = """
            uniform mat4 uWideTexMatrix;
            uniform mat4 uUltraTexMatrix;
            uniform int uRenderMode;
            uniform float uUltraScale;
            uniform vec2 uUltraOffset;
            attribute vec4 aPosition;
            attribute vec4 aSourcePos;
            attribute vec4 aTexCoord;
            varying vec2 vTexCoord;
            varying vec2 vRawWideUv;

            void main() {
                gl_Position = aPosition;
                if (uRenderMode == 0) {
                    vRawWideUv = vec2(0.5, 0.5);
                    vec2 ultraPos = (aSourcePos.xy - uUltraOffset) / uUltraScale;
                    vec2 ultraUv = ultraPos * 0.5 + 0.5;
                    vTexCoord = (uUltraTexMatrix * vec4(clamp(ultraUv, 0.0, 1.0), 0.0, 1.0)).xy;
                } else {
                    vRawWideUv = aTexCoord.xy;
                    vTexCoord = (uWideTexMatrix * vec4(aTexCoord.xy, 0.0, 1.0)).xy;
                }
            }
        """

        const val FRAGMENT_SHADER = """
            #extension GL_OES_EGL_image_external : require
            precision mediump float;
            varying vec2 vTexCoord;
            varying vec2 vRawWideUv;
            uniform samplerExternalOES uWideTex;
            uniform samplerExternalOES uUltraTex;
            uniform int uRenderMode;
            uniform float uWideAlpha;
            uniform float uEdgeFeather;

            void main() {
                if (uRenderMode == 0) {
                    gl_FragColor = vec4(texture2D(uUltraTex, vTexCoord).rgb, 1.0);
                    return;
                }
                vec4 wideColor = texture2D(uWideTex, vTexCoord);
                float alpha = uWideAlpha;
                if (uEdgeFeather > 0.5) {
                    float edgeX = smoothstep(0.0, 0.02, vRawWideUv.x) * (1.0 - smoothstep(0.98, 1.0, vRawWideUv.x));
                    float edgeY = smoothstep(0.0, 0.02, vRawWideUv.y) * (1.0 - smoothstep(0.98, 1.0, vRawWideUv.y));
                    alpha = clamp(uWideAlpha * edgeX * edgeY, 0.0, 1.0);
                }
                gl_FragColor = vec4(wideColor.rgb, alpha);
            }
        """
    }
}

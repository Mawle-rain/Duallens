package com.fynixar.smoothdualcam

import android.Manifest
import android.annotation.SuppressLint
import android.content.ContentValues
import android.content.Context
import android.content.res.Configuration
import android.content.pm.PackageManager
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Color
import android.graphics.Matrix as AndroidMatrix
import android.graphics.drawable.ShapeDrawable
import android.graphics.drawable.shapes.RoundRectShape
import android.media.ExifInterface
import android.media.MediaScannerConnection
import android.hardware.Sensor
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.os.Build
import android.os.Bundle
import android.os.Environment
import android.os.Handler
import android.os.HandlerThread
import android.os.Looper
import android.os.SystemClock
import android.provider.MediaStore
import android.util.Log
import android.util.Range
import android.util.Size
import android.view.GestureDetector
import android.view.Gravity
import android.view.MotionEvent
import android.view.ScaleGestureDetector
import android.view.Surface
import android.opengl.GLSurfaceView
import android.view.View
import android.graphics.Typeface
import android.widget.Button
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.SeekBar
import android.widget.Switch
import android.widget.TextView
import android.widget.Toast
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AppCompatActivity
import androidx.core.content.ContextCompat
import androidx.core.view.ViewCompat
import androidx.core.view.WindowCompat
import androidx.core.view.WindowInsetsCompat
import androidx.core.view.WindowInsetsControllerCompat
import java.io.ByteArrayInputStream
import java.io.File
import java.io.FileOutputStream
import java.nio.ByteBuffer
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import java.util.concurrent.TimeUnit
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.roundToInt
import kotlin.math.tanh

// Top-level constants and data classes
private const val PREFS_NAME = "smooth_lens_calib"
private const val PHOTO_ALBUM_FOLDER = "SmoothLensCam"
private const val PHOTO_JPEG_QUALITY = 98
private const val FOCUS_MANUAL_STEPS = 40
private const val CALIB_FOCUS_UI_UPDATE_MS = 60L
private const val CALIB_STATUS_UPDATE_MS = 200L
private const val FOCUS_STATUS_UPDATE_MS = 120L
private const val WB_MIN_KELVIN = 2300
private const val WB_STEP_KELVIN = 100
private const val WB_STEP_COUNT = 53 // 2300K .. 7500K in 100K increments

// Normal Video Mode fc DEBUG sliders: linear 0.10 .. 2.50 Hz in 0.05 steps.
private const val ROLL_FC_DEFAULT_HZ = 2.00f

private data class ShutterStep(val label: String, val exposureNs: Long)

private val STANDARD_SHUTTER_STEPS = listOf(
    ShutterStep("1/4000", 250_000L),
    ShutterStep("1/2000", 500_000L),
    ShutterStep("1/1000", 1_000_000L),
    ShutterStep("1/500", 2_000_000L),
    ShutterStep("1/250", 4_000_000L),
    ShutterStep("1/125", 8_000_000L),
    ShutterStep("1/60", 16_666_667L),
    ShutterStep("1/30", 33_333_333L),
    ShutterStep("1/15", 66_666_667L),
    ShutterStep("1/8", 125_000_000L),
    ShutterStep("1/4", 250_000_000L)
)
private val STANDARD_ISO_STEPS = listOf(100, 200, 400, 800, 1600, 3200)

private const val KEY_FAR_DIOPTER = "far_diopter"
private const val KEY_FAR_OFFSET_X = "far_offset_x"
private const val KEY_FAR_OFFSET_Y = "far_offset_y"
private const val KEY_FAR_SCALE = "far_scale"
private const val KEY_NEAR_DIOPTER = "near_diopter"
private const val KEY_NEAR_OFFSET_X = "near_offset_x"
private const val KEY_NEAR_OFFSET_Y = "near_offset_y"
private const val KEY_NEAR_SCALE = "near_scale"

// Last-used UI / debug settings (restored on launch).
private const val KEY_EIS_ENABLED = "ui_eis_enabled"
private const val KEY_ROLL_SIGN_FLIP = "ui_roll_sign_flip"
private const val KEY_ROLL_TEST_MODE = "ui_roll_test_mode"
private const val KEY_EIS_MODE = "ui_eis_mode"
private const val KEY_FC_MIGRATED_V1 = "fc_migrated_v1"
// Legacy key, read once by the migration and then removed.
private const val LEGACY_KEY_BASE_FC = "ui_base_fc"
private const val KEY_RS_V2 = "ui_rs_v2"
private const val KEY_FC_WIDE_YAW = "ui_fc_wide_yaw"
private const val KEY_FC_WIDE_PITCH = "ui_fc_wide_pitch"
private const val KEY_FC_WIDE_ROLL = "ui_fc_wide_roll"
private const val KEY_FC_ULTRA_YAW = "ui_fc_ultra_yaw"
private const val KEY_FC_ULTRA_PITCH = "ui_fc_ultra_pitch"
private const val KEY_FC_ULTRA_ROLL = "ui_fc_ultra_roll"
private const val KEY_WIDE_RS_FACTOR = "ui_wide_rs_factor"
private const val KEY_ULTRA_RS_FACTOR = "ui_ultra_rs_factor"

// DEBUG rolling-shutter factor sliders: 0.00 … +2.50 in 0.05 steps.
private const val RS_FACTOR_MIN = 0.0f
private const val RS_FACTOR_MAX = 2.5f
private const val RS_FACTOR_STEP = 0.05f
private const val RS_FACTOR_STEPS = 50
private const val KEY_POWER_SAVE = "ui_power_save"
private const val KEY_FPS = "ui_fps"
private const val KEY_STREAM_1080 = "ui_stream_1080"

// Action Mode settings
private const val KEY_ACTION_MODE_ENABLED = "ui_action_mode_enabled"
private const val KEY_SAVED_ZOOM_BEFORE_ACTION = "ui_saved_zoom_before_action"

// Preset zoom animation cubic-bezier easing curve
private const val KEY_ZOOM_EASING_X1 = "ui_zoom_easing_x1"
private const val KEY_ZOOM_EASING_Y1 = "ui_zoom_easing_y1"
private const val KEY_ZOOM_EASING_X2 = "ui_zoom_easing_x2"
private const val KEY_ZOOM_EASING_Y2 = "ui_zoom_easing_y2"
private const val KEY_ZOOM_ANIM_DURATION_MS = "zoom_anim_duration_ms"
private const val ZOOM_ANIM_DURATION_MIN_MS = 100
private const val ZOOM_ANIM_DURATION_MAX_MS = 1500
private const val ZOOM_ANIM_DURATION_DEFAULT_MS = 520
private const val ZOOM_ANIM_DURATION_STEP_MS = 10

// Photo Pro manual control settings
private const val KEY_PHOTO_PRO_TAB = "photo_pro_tab"
private const val KEY_PHOTO_PRO_FOCUS_IDX = "photo_pro_focus_idx"
private const val KEY_PHOTO_PRO_SHUTTER_IDX = "photo_pro_shutter_idx"
private const val KEY_PHOTO_PRO_ISO_IDX = "photo_pro_iso_idx"
private const val KEY_PHOTO_PRO_WB_IDX = "photo_pro_wb_idx"

// Video Pro manual control settings
private const val KEY_VIDEO_PRO_TAB = "video_pro_tab"
private const val KEY_VIDEO_PRO_FOCUS_IDX = "video_pro_focus_idx"
private const val KEY_VIDEO_PRO_SHUTTER_IDX = "video_pro_shutter_idx"
private const val KEY_VIDEO_PRO_ISO_IDX = "video_pro_iso_idx"
private const val KEY_VIDEO_PRO_WB_IDX = "video_pro_wb_idx"

class MainActivity : AppCompatActivity(), Camera2Controller.Listener {

    private enum class ProParamTab {
        FOCUS,
        SHUTTER,
        ISO,
        WB
    }

    private enum class ParallaxMode {
        NONE,
        STATIC_CALIBRATION,
        AUTO_CHECK
    }

    private lateinit var glSurfaceView: AspectRatioGlSurfaceView
    private lateinit var viewfinderMaskView: ViewfinderMaskOverlayView
    private lateinit var gridOverlayView: GridOverlayView
    private lateinit var focusIndicatorView: FocusIndicatorView
    private lateinit var viewShutterFlash: View
    private lateinit var tvRecordingTimer: TextView
    private lateinit var tvActiveLensStatus: TextView
    private lateinit var tvFocusStatus: TextView
    private lateinit var layoutTopOverlay: LinearLayout
    private lateinit var layoutTopToolbar: LinearLayout
    private lateinit var layoutBottomControls: LinearLayout
    private lateinit var btnGrid: TextView
    private lateinit var btnTorch: TextView
    private lateinit var btnEv: TextView
    private lateinit var btnCalib: TextView
    private lateinit var btnCheckParallax: TextView
    private lateinit var btnResolution: TextView
    private lateinit var btnFps: TextView
    private lateinit var btnEis: TextView
    private lateinit var btnZoomCurve: TextView
    private lateinit var btnVideoPro: TextView
    private lateinit var btnActionMode: TextView
    private lateinit var layoutActionModeBar: LinearLayout
    private lateinit var tvActionModeBadge: TextView
    private lateinit var btnPowerSave: Switch
    private lateinit var btnLogRecord: TextView
    private lateinit var layoutDebugPanel: ScrollView
    private lateinit var layoutDebugContent: LinearLayout
    private lateinit var tvDebugHeader: TextView
    private lateinit var btnDebugEis: TextView
    private lateinit var btnRollTestOff: TextView
    private lateinit var btnRollTestPlus: TextView
    private lateinit var btnRollTestMinus: TextView
    private lateinit var btnRollSignNormal: TextView
    private lateinit var btnRollSignFlip: TextView
    private lateinit var btnEisModeAuto: TextView
    private lateinit var btnEisModeManual: TextView
    private lateinit var layoutDebugManualControls: LinearLayout
    private lateinit var tvEisAutoValues: TextView
    private lateinit var btnDebugRsV2: TextView
    private lateinit var tvDebugEisStatus: TextView
    private lateinit var seekFcWideYaw: SeekBar
    private lateinit var seekFcWidePitch: SeekBar
    private lateinit var seekFcWideRoll: SeekBar
    private lateinit var seekFcUltraRoll: SeekBar
    private lateinit var seekFcUltraYaw: SeekBar
    private lateinit var seekFcUltraPitch: SeekBar
    private lateinit var seekWideRsFactor: SeekBar
    private lateinit var seekUltraRsFactor: SeekBar
    private lateinit var btnPhotoOutput: TextView
    private lateinit var layoutPhotoOutputOptions: LinearLayout
    private lateinit var optRatio4_3: TextView
    private lateinit var optRatio9_16: TextView
    private lateinit var optRatio1_1: TextView
    private lateinit var optRatio21_9: TextView
    private lateinit var layoutEvPanel: LinearLayout
    private lateinit var tvEvValueLabel: TextView
    private lateinit var btnEvReset: TextView
    private lateinit var rulerEv: ProRulerView
    private lateinit var layoutPhotoProPanel: LinearLayout
    private lateinit var tvProParamTitle: TextView
    private lateinit var tvProParamValue: TextView
    private lateinit var btnProAuto: TextView
    private lateinit var rulerPhotoPro: ProRulerView
    private lateinit var tabProFocus: TextView
    private lateinit var tabProShutter: TextView
    private lateinit var tabProIso: TextView
    private lateinit var tabProWb: TextView

    // Video Mode Pro Panel (separate from Photo Pro)
    private lateinit var layoutVideoProPanel: LinearLayout
    private lateinit var tvVideoProParamTitle: TextView
    private lateinit var tvVideoProParamValue: TextView
    private lateinit var btnVideoProAuto: TextView
    private lateinit var rulerVideoPro: ProRulerView
    private lateinit var tabVideoProFocus: TextView
    private lateinit var tabVideoProShutter: TextView
    private lateinit var tabVideoProIso: TextView
    private lateinit var tabVideoProWb: TextView

    // Video Pro state (separate from Photo Pro)
    private var activeVideoProTab: ProParamTab = ProParamTab.FOCUS
    private var videoManualFocusIndex: Int = 0
    private var videoManualShutterIndex: Int = 0
    private var videoManualIsoIndex: Int = 0
    private var videoManualWbIndex: Int = 0
    private var lastVideoProLensIsUltra: Boolean = false
    private lateinit var layoutCalibPanel: LinearLayout
    private lateinit var layoutCalibTabRow: LinearLayout
    private lateinit var tvCalibFocus: TextView
    private lateinit var tvCalibGuide: TextView
    private lateinit var tvCalibSavedSummary: TextView
    private lateinit var btnCalibReset: TextView
    private lateinit var btnCalibClose: TextView
    private lateinit var tabCalibFar: TextView
    private lateinit var tabCalibNear: TextView
    private lateinit var tvOffsetXLabel: TextView
    private lateinit var seekOffsetX: SeekBar
    private lateinit var tvOffsetYLabel: TextView
    private lateinit var seekOffsetY: SeekBar
    private lateinit var tvFovScaleLabel: TextView
    private lateinit var seekFovScale: SeekBar
    private lateinit var btnSetFarPoint: Button
    private var isCalibFarTabActive = true
    private lateinit var zoomControlView: IphoneZoomControlView
    private lateinit var layoutZoomCurvePanel: LinearLayout
    private lateinit var zoomCurveEditorView: CubicBezierEditorView
    private lateinit var seekZoomDuration: SeekBar
    private lateinit var tvZoomDurationValue: TextView
    private var zoomEasing: CubicBezierEasing = CubicBezierEasing.DEFAULT
    private var zoomAnimDurationMs: Int = ZOOM_ANIM_DURATION_DEFAULT_MS
    private lateinit var layoutModeSwitcher: LinearLayout
    private lateinit var btnModePhoto: TextView
    private lateinit var btnModeVideo: TextView
    private lateinit var btnRecordContainer: FrameLayout
    private lateinit var recordButtonInner: View
    private lateinit var layoutPermission: LinearLayout
    private lateinit var btnGrantPermission: Button

    private lateinit var renderer: SmoothGlRenderer
    private lateinit var cameraController: Camera2Controller
    private lateinit var videoRecorder: VideoRecorder
    private lateinit var scaleGestureDetector: ScaleGestureDetector
    private lateinit var tapGestureDetector: GestureDetector

    private val mainHandler = Handler(Looper.getMainLooper())
    private var recordingUiStartElapsedMs = 0L
    private var isGridEnabled = false
    private var isTorchEnabled = false
    private var parallaxMode = ParallaxMode.NONE
    private val isCalibrationMode: Boolean
        get() = parallaxMode != ParallaxMode.NONE
    private val isParallaxCheckMode: Boolean
        get() = parallaxMode == ParallaxMode.AUTO_CHECK
    private var isPhotoMode = false
    private var isCapturingPhoto = false
    private var isPowerSaveModeEnabled = true
    private var selectedStreamSize: Size = Camera2Controller.SIZE_1080P
    private var selectedFps: Int = Camera2Controller.DEFAULT_FPS
    private var selectedPhotoOutputRatio: PhotoOutputRatio = PhotoOutputRatio.RATIO_4_3
    private var currentEvStops = 0.0f

    // EIS State
    private var isEisEnabled = true  // Enabled by default
    private var isDebugPanelExpanded = false
    private var selectedRollTestMode = SmoothGlRenderer.RollTestMode.OFF
    private var selectedRollSignFlip = false
    private var isEisAutoMode = false  // Manual (default) vs Otomatis DEBUG mode

    private var isRsV2Enabled = true
    // Per-lens, per-axis manual cutoffs (Hz), range 0.1-2.5, remembered per lens/axis.
    private var fcWideYaw = 0.80f
    private var fcWidePitch = 0.63f
    private var fcWideRoll = ROLL_FC_DEFAULT_HZ   // 2.00 Hz default for Wide Roll
    private var fcUltraYaw = 0.92f
    private var fcUltraPitch = 0.70f
    private var fcUltraRoll = ROLL_FC_DEFAULT_HZ   // 2.00 Hz default for Ultrawide Roll

    // Action Mode state (extreme stabilization with Ultrawide crop)
    private var isActionModeEnabled = false
    private var savedZoomBeforeActionMode: Float = 1.0f
    private var savedIsPhotoModeBeforeAction = false
    private var savedPowerSaveBeforeAction = false

    // Action Mode Post-Stabilization state
    private var isActionModePostStabilizing = false
    private var actionModeRawVideoPath: String? = null
    private lateinit var layoutPostStabilizeOverlay: LinearLayout
    private lateinit var tvPostStabilizeStatus: TextView
    private lateinit var postStabilizeProgressBar: android.widget.ProgressBar

    // Per-lens rolling-shutter calibration factors (debug sliders, 0.00 … +2.50).
    private var wideRsFactor = SmoothGlRenderer.WIDE_RS_FACTOR_DEFAULT
    private var ultraRsFactor = SmoothGlRenderer.ULTRA_RS_FACTOR_DEFAULT

    // Debug log recording state
    private var isLogRecording = false
    private var isLogSaving = false
    private var logRecordStartTimeMs = 0L
    private val logRecordDurationMs = 10_000L
    private lateinit var logRecordCountdownRunnable: Runnable
    private val logRecordCountdownRunnableImpl: Runnable = Runnable {
        if (isLogRecording) {
            val elapsed = SystemClock.elapsedRealtime() - logRecordStartTimeMs
            val remaining = (logRecordDurationMs - elapsed) / 1000 + 1
            btnLogRecord.text = "LOG: ${remaining}s"
            if (elapsed < logRecordDurationMs) {
                mainHandler.postDelayed(logRecordCountdownRunnable, 100)
            } else {
                stopLogRecording()
            }
        }
    }
    
    init {
        logRecordCountdownRunnable = logRecordCountdownRunnableImpl
    }

    private lateinit var sensorManager: SensorManager
    private var gyroscope: Sensor? = null
    private var gyroThread: HandlerThread? = null
    private var gyroHandler: android.os.Handler? = null
    @Volatile
    private var firstGyroThreadNameAfterResume: String? = null
    private val gyroListener = object : SensorEventListener {
        override fun onSensorChanged(event: SensorEvent?) {
            if (firstGyroThreadNameAfterResume == null) {
                firstGyroThreadNameAfterResume = Thread.currentThread().name
            }
            event?.let { renderer.onGyroData(it) }
        }
        override fun onAccuracyChanged(sensor: android.hardware.Sensor?, accuracy: Int) {}
    }

    // Photo Mode Pro Manual Control State
    private var activeProTab: ProParamTab = ProParamTab.FOCUS
    private var manualFocusIndex: Int = 0 // 0 = Auto, 1..41 = 0.0..minFocusDistance
    private var manualShutterIndex: Int = 0 // 0 = Auto, 1..N = activeShutterSteps[i - 1]
    private var manualIsoIndex: Int = 0 // 0 = Auto, 1..N = activeIsoSteps[i - 1]
    private var manualWbIndex: Int = 0 // 0 = Auto, 1..53 = 2300K..7500K (step 100K)

    private var wideMinFocusDistance: Float = 10.0f
    private var wideExposureRange: Range<Long>? = null
    private var ultraExposureRange: Range<Long>? = null
    private var wideIsoRange: Range<Int>? = null
    private var ultraIsoRange: Range<Int>? = null
    private var activeShutterSteps: List<ShutterStep> = STANDARD_SHUTTER_STEPS
    private var activeIsoSteps: List<Int> = STANDARD_ISO_STEPS
    private var lastProLensIsUltra: Boolean = false

    private var wideSurface: Surface? = null
    private var ultraSurface: Surface? = null
    private var displayedZoom: Float = SmoothGlRenderer.DEFAULT_ZOOM
    private var manualTargetZoom: Float = SmoothGlRenderer.DEFAULT_ZOOM
    private var lastHotSwapIsUltra: Boolean = false
    @Volatile
    private var latestFocusDiopters: Float = 0.0f
    private var lastFocusUiUpdateMs: Long = 0L
    private var operatingMode: Camera2Controller.OperatingMode =
        Camera2Controller.OperatingMode.DETECTING
    private var isResumed = false
    private var hasRequestedInitialPermissions = false

    private var savedCalibration = ParallaxCalibration()

    private val timerTicker = object : Runnable {
        override fun run() {
            if (!videoRecorder.isRecording) return
            val elapsedSec = ((SystemClock.elapsedRealtime() - recordingUiStartElapsedMs) / 1000L)
                .coerceAtLeast(0L)
            val mins = elapsedSec / 60L
            val secs = elapsedSec % 60L
            tvRecordingTimer.text = String.format(Locale.US, "REC %02d:%02d", mins, secs)
            mainHandler.postDelayed(this, 250L)
        }
    }

    // Status fokus di panel kalibrasi diperbarui berkala, termasuk saat AF sedang diam.
    private val calibStatusTicker = object : Runnable {
        override fun run() {
            if (!isCalibrationMode) return
            updateCalibFocusIndicator()
            mainHandler.postDelayed(this, CALIB_STATUS_UPDATE_MS)
        }
    }

    // Label status fokus ringkas di layar utama (diperbarui ~120 ms).
    private val focusStatusTicker = object : Runnable {
        override fun run() {
            updateFocusStatusUi()
            if (::tvDebugEisStatus.isInitialized && ::renderer.isInitialized) {
                tvDebugEisStatus.text = renderer.getEisStatusOverlay()
            }
            mainHandler.postDelayed(this, FOCUS_STATUS_UPDATE_MS)
        }
    }

    private val requestPermissionsLauncher = registerForActivityResult(
        ActivityResultContracts.RequestMultiplePermissions()
    ) { _ ->
        if (hasCameraPermission()) {
            layoutPermission.visibility = View.GONE
            maybeStartCamera()
        } else {
            layoutPermission.visibility = View.VISIBLE
        }
    }

    @SuppressLint("ClickableViewAccessibility")
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        configureEdgeToEdge()
        setContentView(R.layout.activity_main)

        bindViews()
        applySystemBarInsets()

        savedCalibration = loadCalibrationFromPrefs()
        loadUiSettingsFromPrefs()
        zoomCurveEditorView.setEasing(zoomEasing)

        cameraController = Camera2Controller(this, this)
        cameraController.setPowerSaveModeEnabled(isPowerSaveModeEnabled)
        cameraController.setEisCaptureEnabled(isEisEnabled)
        cameraController.setEisCaptureTimingEnabled(isEisEnabled)
        cameraController.updateCalibrationConstraints(savedCalibration)
        videoRecorder = VideoRecorder(this)

        renderer = SmoothGlRenderer(
            glSurfaceView = glSurfaceView,
            onSurfacesReady = { sWide, sUltra ->
                wideSurface = sWide
                ultraSurface = sUltra
                if (isResumed && hasCameraPermission()) {
                    maybeStartCamera()
                }
            },
            onRenderedZoomChanged = { renderedZoom, generation ->
                // Ignore stale UI/zoom echoes posted by an older animation generation.
                if (generation == renderer.getZoomAnimGeneration()) {
                    displayedZoom = renderedZoom
                    zoomControlView.syncRenderedZoom(renderedZoom)
                    cameraController.onZoomChanged(renderedZoom, generation)
                    maybeSwitchHotSwapLens(renderedZoom)
                    val nowUltra = renderedZoom < 1.0f
                    if (nowUltra != lastProLensIsUltra) {
                        lastProLensIsUltra = nowUltra
                        lastVideoProLensIsUltra = nowUltra
                        refreshActiveHardwareStepLists()
                        if (isPhotoMode) {
                            updatePhotoProPanelUi()
                            updatePhotoOutputUi()
                        } else {
                            updateVideoProPanelUi()
                        }
                    }
                    updateStatusUi()
                }
            }
        )
        renderer.calibration = savedCalibration
        renderer.setTargetFps(selectedFps)
        renderer.setPhotoModeEnabled(isPhotoMode)
        cameraController.setFocusDiopterSink { diopter ->
            renderer.updateFocusDiopter(diopter)
        }

        // Initialize EIS sensor manager and dedicated 200 Hz gyro thread
        sensorManager = getSystemService(Context.SENSOR_SERVICE) as SensorManager
        
        // Use ONLY uncalibrated gyroscope to avoid Android HAL bias-drift oscillation
        gyroscope = sensorManager.getDefaultSensor(Sensor.TYPE_GYROSCOPE_UNCALIBRATED)
        
        // Always using uncalibrated gyro - pass true for bias compensation
        renderer.setUsingUncalibratedGyro(true)

        glSurfaceView.setEGLContextClientVersion(2)
        glSurfaceView.setEGLConfigChooser(SmoothGlRenderer.RecordableEglConfigChooser())
        glSurfaceView.setRenderer(renderer)
        // Start continuous rendering immediately to consume camera frames and prevent buffer queue overflow
        glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
        renderer.onRequestRender = {
            glSurfaceView.requestRender()
        }
        renderer.onZoomSettled = { settledZoom, generation ->
            if (!renderer.isZoomTransitionActive()) {
                glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_WHEN_DIRTY
            }
            cameraController.onZoomSettled(settledZoom, generation)
        }

        applyZoomAnimDuration(zoomAnimDurationMs, persist = false)
        renderer.setZoomEasing(zoomEasing)
        renderer.setZoomImmediate(displayedZoom)
        cameraController.detectLenses()
        renderer.setUltrawideEnabled(cameraController.ultrawideCameraId != null)
        renderer.updateEisEnabled(isEisEnabled)
        renderer.setEisCaptureTimingEnabled(isEisEnabled)
        renderer.setEisRollTestMode(selectedRollTestMode)
        renderer.setEisRollSignFlip(selectedRollSignFlip)
        renderer.setRsV2Enabled(isRsV2Enabled)
        applyEisSettingsToRenderer()
        renderer.onActionModeUltraReady = {
            cameraController.onActionModeUltraFrameReady()
        }
        renderer.setActionModeEnabled(isActionModeEnabled, SmoothGlRenderer.ACTION_MODE_CROP_SCALE)
        cameraController.setActionModeEnabled(isActionModeEnabled, savedZoomBeforeActionMode)

        setupPreviewGestures()
        setupTopToolbarAndPanels()
        setupModeSwitcherAndPhotoProPanel()
        setupRecordingControl()

        zoomControlView.isUltrawideAvailable = cameraController.ultrawideCameraId != null
        zoomControlView.isVideoMode = !isPhotoMode
        zoomControlView.syncExternalZoom(displayedZoom)
        zoomControlView.onZoomDragStateChanged = { dragging ->
            renderer.setUserDraggingZoom(dragging)
            cameraController.setUserDraggingZoom(dragging)
            if (dragging) {
                cameraController.cancelPresetAnimation(
                    renderer.getZoomAnimGeneration(),
                    "drag"
                )
            }
        }
        zoomControlView.onPresetClicked = { targetZoom ->
            manualTargetZoom = targetZoom
            val start = renderer.animateZoomToWithInfo(
                targetZoom,
                caller = "presetTap",
                ispTarget = cameraController.getAppliedWideIspZoom()
            )
            if (!start.ignored) {
                maybeSwitchHotSwapLens(targetZoom)
                glSurfaceView.renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
                cameraController.onZoomTargetChanged(
                    targetZoom,
                    isPresetAnimation = true,
                    animationDurationMs = start.durationMs,
                    animationGeneration = start.generation
                )
            }
        }
        zoomControlView.onManualZoomChanged = { targetZoom ->
            manualTargetZoom = targetZoom
            maybeSwitchHotSwapLens(targetZoom)
            renderer.setManualZoom(targetZoom)
            cameraController.onZoomTargetChanged(
                targetZoom,
                animationGeneration = renderer.getZoomAnimGeneration()
            )
        }

        btnGrantPermission.setOnClickListener {
            requestCameraAndAudioPermissions()
        }

        updateStatusUi()
        updateToolbarButtonsUi()
        applyPhotoOrVideoModeUi()
        updateFocusStatusUi()
    }

    private fun bindViews() {
        glSurfaceView = findViewById(R.id.glSurfaceView)
        viewfinderMaskView = findViewById(R.id.viewfinderMaskView)
        gridOverlayView = findViewById(R.id.gridOverlayView)
        focusIndicatorView = findViewById(R.id.focusIndicatorView)
        viewShutterFlash = findViewById(R.id.viewShutterFlash)
        tvRecordingTimer = findViewById(R.id.tvRecordingTimer)
        tvActiveLensStatus = findViewById(R.id.tvActiveLensStatus)
        tvFocusStatus = findViewById(R.id.tvFocusStatus)
        layoutTopOverlay = findViewById(R.id.layoutTopOverlay)
        layoutTopToolbar = findViewById(R.id.layoutTopToolbar)
        layoutBottomControls = findViewById(R.id.layoutBottomControls)
        btnLogRecord = findViewById(R.id.btnLogRecord)
        tvDebugHeader = findViewById(R.id.btnDebugToggle)
        layoutDebugPanel = findViewById(R.id.layoutDebugPanel)
        layoutDebugContent = findViewById(R.id.layoutDebugContent)
        btnGrid = findViewById(R.id.btnGrid)
        btnTorch = findViewById(R.id.btnTorch)
        btnEv = findViewById(R.id.btnEv)
        btnCalib = findViewById(R.id.btnCalib)
        btnCheckParallax = findViewById(R.id.btnCheckParallax)
        btnResolution = findViewById(R.id.btnResolution)
        btnFps = findViewById(R.id.btnFps)
        btnPhotoOutput = findViewById(R.id.btnPhotoOutput)
        btnEis = findViewById(R.id.btnEis)
        btnZoomCurve = findViewById(R.id.btnZoomCurve)
        btnPowerSave = findViewById(R.id.btnPowerSave)
        btnPowerSave.isChecked = isPowerSaveModeEnabled
        btnPowerSave.setOnCheckedChangeListener { _, checked ->
            setPowerSaveModeEnabled(checked)
        }
        btnVideoPro = findViewById(R.id.btnVideoPro)
        btnActionMode = findViewById(R.id.btnActionMode)
        layoutActionModeBar = findViewById(R.id.layoutActionModeBar)
        tvActionModeBadge = findViewById(R.id.tvActionModeBadge)

        layoutPhotoOutputOptions = findViewById(R.id.layoutPhotoOutputOptions)
        optRatio4_3 = findViewById(R.id.optRatio4_3)
        optRatio9_16 = findViewById(R.id.optRatio9_16)
        optRatio1_1 = findViewById(R.id.optRatio1_1)
        optRatio21_9 = findViewById(R.id.optRatio21_9)
        layoutEvPanel = findViewById(R.id.layoutEvPanel)
        tvEvValueLabel = findViewById(R.id.tvEvValueLabel)
        btnEvReset = findViewById(R.id.btnEvReset)
        rulerEv = findViewById(R.id.rulerEv)
        layoutPhotoProPanel = findViewById(R.id.layoutPhotoProPanel)
        tvProParamTitle = findViewById(R.id.tvProParamTitle)
        tvProParamValue = findViewById(R.id.tvProParamValue)
        btnProAuto = findViewById(R.id.btnProAuto)
        rulerPhotoPro = findViewById(R.id.rulerPhotoPro)
        tabProFocus = findViewById(R.id.tabProFocus)
        tabProShutter = findViewById(R.id.tabProShutter)
        tabProIso = findViewById(R.id.tabProIso)
        tabProWb = findViewById(R.id.tabProWb)

        layoutVideoProPanel = findViewById(R.id.layoutVideoProPanel)
        tvVideoProParamTitle = findViewById(R.id.tvVideoProParamTitle)
        tvVideoProParamValue = findViewById(R.id.tvVideoProParamValue)
        btnVideoProAuto = findViewById(R.id.btnVideoProAuto)
        rulerVideoPro = findViewById(R.id.rulerVideoPro)
        tabVideoProFocus = findViewById(R.id.tabVideoProFocus)
        tabVideoProShutter = findViewById(R.id.tabVideoProShutter)
        tabVideoProIso = findViewById(R.id.tabVideoProIso)
        tabVideoProWb = findViewById(R.id.tabVideoProWb)
        layoutCalibPanel = findViewById(R.id.layoutCalibPanel)
        tvCalibFocus = findViewById(R.id.tvCalibFocus)
        tvCalibFocus.isSingleLine = false
        tvCalibFocus.maxLines = 2
        tvCalibSavedSummary = findViewById(R.id.tvCalibSavedSummary)
        btnCalibReset = findViewById(R.id.btnCalibReset)
        btnCalibClose = findViewById(R.id.btnCalibClose)
        tvOffsetXLabel = findViewById(R.id.tvOffsetXLabel)
        seekOffsetX = findViewById(R.id.seekOffsetX)
        tvOffsetYLabel = findViewById(R.id.tvOffsetYLabel)
        seekOffsetY = findViewById(R.id.seekOffsetY)
        tvFovScaleLabel = findViewById(R.id.tvFovScaleLabel)
        seekFovScale = findViewById(R.id.seekFovScale)
        btnSetFarPoint = findViewById(R.id.btnSetFarPoint)
        zoomControlView = findViewById(R.id.zoomControlView)
        layoutZoomCurvePanel = findViewById(R.id.layoutZoomCurvePanel)
        zoomCurveEditorView = findViewById(R.id.zoomCurveEditorView)
        seekZoomDuration = findViewById(R.id.seekZoomDuration)
        tvZoomDurationValue = findViewById(R.id.tvZoomDurationValue)
        layoutModeSwitcher = findViewById(R.id.layoutModeSwitcher)
        btnModePhoto = findViewById(R.id.btnModePhoto)
        btnModeVideo = findViewById(R.id.btnModeVideo)
        btnRecordContainer = findViewById(R.id.btnRecordContainer)
        recordButtonInner = findViewById(R.id.recordButtonInner)
        layoutPermission = findViewById(R.id.layoutPermission)
        btnGrantPermission = findViewById(R.id.btnGrantPermission)

        // Create post-stabilization overlay programmatically
        createPostStabilizeOverlay()

        setupDebugPanel()
    }

    private fun createPostStabilizeOverlay() {
        layoutPostStabilizeOverlay = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER
            setBackgroundColor(Color.parseColor("#E0000000"))
            visibility = View.GONE
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        }

        val contentContainer = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER
            setPadding(dpToPx(32), dpToPx(24), dpToPx(32), dpToPx(24))
            val cardBg = ShapeDrawable(RoundRectShape(floatArrayOf(16f, 16f, 16f, 16f, 16f, 16f, 16f, 16f), null, null))
            cardBg.paint.color = Color.parseColor("#1A1C20")
            background = cardBg
            elevation = 8f
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply {
                gravity = Gravity.CENTER
            }
        }

        val iconView = android.widget.ImageView(this).apply {
            setImageResource(android.R.drawable.stat_sys_download)
            setColorFilter(Color.parseColor("#FFD60A"))
            layoutParams = LinearLayout.LayoutParams(dpToPx(48), dpToPx(48)).apply {
                gravity = Gravity.CENTER
                bottomMargin = dpToPx(16)
            }
        }

        tvPostStabilizeStatus = TextView(this).apply {
            text = "Menstabilkan video Action Mode..."
            textSize = 16f
            typeface = Typeface.DEFAULT_BOLD
            setTextColor(Color.parseColor("#FFFFFFFF"))
            gravity = Gravity.CENTER
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply {
                bottomMargin = dpToPx(12)
                gravity = Gravity.CENTER
            }
        }

        postStabilizeProgressBar = android.widget.ProgressBar(this, null, android.R.attr.progressBarStyleHorizontal).apply {
            layoutParams = LinearLayout.LayoutParams(dpToPx(200), dpToPx(6)).apply {
                gravity = Gravity.CENTER
            }
            setMax(100)
            progress = 0
            progressTintList = android.content.res.ColorStateList.valueOf(Color.parseColor("#FFD60A"))
            backgroundTintList = android.content.res.ColorStateList.valueOf(Color.parseColor("#3A3D42"))
        }

        contentContainer.addView(iconView)
        contentContainer.addView(tvPostStabilizeStatus)
        contentContainer.addView(postStabilizeProgressBar)
        layoutPostStabilizeOverlay.addView(contentContainer)

        // Add to root view
        val rootView = findViewById<android.view.ViewGroup>(android.R.id.content)
        rootView.addView(layoutPostStabilizeOverlay)
    }

    private fun setupDebugPanel() {
        tvDebugHeader.setOnClickListener {
            isDebugPanelExpanded = !isDebugPanelExpanded
            updateDebugPanelUi()
        }

        layoutDebugContent.removeAllViews()

        tvDebugEisStatus = TextView(this).apply {
            text = if (::renderer.isInitialized) renderer.getEisStatusOverlay() else "EIS st=1 age=-1 n=0"
            textSize = 10f
            typeface = Typeface.MONOSPACE
            setTextColor(Color.parseColor("#FF8CE99A"))
            setPadding(0, dpToPx(2), 0, dpToPx(4))
        }
        layoutDebugContent.addView(tvDebugEisStatus)

        fun debugChip(label: String): TextView {
            return TextView(this).apply {
                text = label
                textSize = 10.5f
                typeface = Typeface.DEFAULT_BOLD
                gravity = Gravity.CENTER
                setBackgroundResource(R.drawable.bg_status_pill)
                setPadding(dpToPx(7), dpToPx(3), dpToPx(7), dpToPx(3))
                isClickable = true
                isFocusable = true
            }
        }

        // EIS mode selector: Otomatis (fixed effective values) or Manual (sliders).
        val eisModeRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dpToPx(4), 0, 0)
        }
        eisModeRow.addView(TextView(this).apply {
            text = "Mode"
            textSize = 10f
            typeface = Typeface.DEFAULT_BOLD
            setTextColor(Color.parseColor("#B3FFFFFF"))
        })
        btnEisModeAuto = debugChip("Otomatis").apply {
            setOnClickListener { setEisAutoMode(true) }
        }
        btnEisModeManual = debugChip("Manual").apply {
            setOnClickListener { setEisAutoMode(false) }
        }
        fun addEisModeChip(chip: TextView) {
            eisModeRow.addView(
                chip,
                LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.WRAP_CONTENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                ).apply { marginStart = dpToPx(4) }
            )
        }
        addEisModeChip(btnEisModeAuto)
        addEisModeChip(btnEisModeManual)
        layoutDebugContent.addView(eisModeRow)

        tvEisAutoValues = TextView(this).apply {
            text = autoEisValuesText()
            textSize = 10f
            typeface = Typeface.MONOSPACE
            setTextColor(Color.parseColor("#CCFFFFFF"))
            setPadding(0, dpToPx(4), 0, dpToPx(2))
        }
        layoutDebugContent.addView(tvEisAutoValues)

        val eisRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dpToPx(4), 0, 0)
        }
        eisRow.addView(TextView(this).apply {
            text = "EIS"
            textSize = 10f
            typeface = Typeface.DEFAULT_BOLD
            setTextColor(Color.parseColor("#B3FFFFFF"))
        })
        btnDebugEis = debugChip("EIS: ON").apply {
            setOnClickListener {
                if (::videoRecorder.isInitialized && videoRecorder.isRecording) {
                    return@setOnClickListener
                }
                setEisEnabledState(!isEisEnabled)
            }
        }
        eisRow.addView(
            btnDebugEis,
            LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { marginStart = dpToPx(6) }
        )
        layoutDebugContent.addView(eisRow)

        val rollRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dpToPx(4), 0, 0)
        }
        rollRow.addView(TextView(this).apply {
            text = "Roll test"
            textSize = 10f
            typeface = Typeface.DEFAULT_BOLD
            setTextColor(Color.parseColor("#B3FFFFFF"))
        })

        btnRollTestOff = debugChip("Off").apply {
            setOnClickListener { setRollTestMode(SmoothGlRenderer.RollTestMode.OFF) }
        }
        btnRollTestPlus = debugChip("+15°").apply {
            setOnClickListener { setRollTestMode(SmoothGlRenderer.RollTestMode.PLUS_15) }
        }
        btnRollTestMinus = debugChip("−15°").apply {
            setOnClickListener { setRollTestMode(SmoothGlRenderer.RollTestMode.MINUS_15) }
        }

        fun addRollChip(chip: TextView) {
            rollRow.addView(
                chip,
                LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.WRAP_CONTENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                ).apply { marginStart = dpToPx(4) }
            )
        }
        addRollChip(btnRollTestOff)
        addRollChip(btnRollTestPlus)
        addRollChip(btnRollTestMinus)
        layoutDebugContent.addView(rollRow)

        val rollSignRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dpToPx(4), 0, 0)
        }
        rollSignRow.addView(TextView(this).apply {
            text = "Roll sign"
            textSize = 10f
            typeface = Typeface.DEFAULT_BOLD
            setTextColor(Color.parseColor("#B3FFFFFF"))
        })
        btnRollSignNormal = debugChip("Normal").apply {
            setOnClickListener { setRollSignFlip(false) }
        }
        btnRollSignFlip = debugChip("Flip").apply {
            setOnClickListener { setRollSignFlip(true) }
        }
        fun addRollSignChip(chip: TextView) {
            rollSignRow.addView(
                chip,
                LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.WRAP_CONTENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                ).apply { marginStart = dpToPx(4) }
            )
        }
        addRollSignChip(btnRollSignNormal)
        addRollSignChip(btnRollSignFlip)
        layoutDebugContent.addView(rollSignRow)

        // Manual-only controls live in this container so Auto mode can hide them.
        layoutDebugManualControls = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
        }
        layoutDebugContent.addView(layoutDebugManualControls)

        fun addDebugToggleRow(label: String, initialText: String, onClick: () -> Unit): TextView {
            val row = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = Gravity.CENTER_VERTICAL
                setPadding(0, dpToPx(4), 0, 0)
            }
            row.addView(TextView(this).apply {
                text = label
                textSize = 10f
                typeface = Typeface.DEFAULT_BOLD
                setTextColor(Color.parseColor("#B3FFFFFF"))
            })
            val chip = debugChip(initialText).apply {
                setOnClickListener { onClick() }
            }
            row.addView(
                chip,
                LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.WRAP_CONTENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                ).apply { marginStart = dpToPx(6) }
            )
            layoutDebugContent.addView(row)
            return chip
        }

        btnDebugRsV2 = addDebugToggleRow("RS v2", "RS v2: ON") {
            setRsV2Enabled(!isRsV2Enabled)
        }

        // Per-lens, per-axis FC sliders: linear 0.10-2.50 Hz, 0.05 Hz step.
        fun addFcSliderRow(
            label: String,
            initialValue: Float,
            minFc: Float = 0.1f,
            maxFc: Float = 2.5f,
            stepFc: Float = 0.05f,
            maxProgress: Int = ((maxFc - minFc) / stepFc).roundToInt(),
            valueFromProgress: (Int) -> Float = { p ->
                (minFc + p * stepFc).coerceIn(minFc, maxFc)
            },
            progressFromValue: (Float) -> Int = { v ->
                (((v - minFc) / stepFc).roundToInt()).coerceIn(0, maxProgress)
            },
            onValueChanged: (Float) -> Unit
        ): SeekBar {
            val row = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = Gravity.CENTER_VERTICAL
                setPadding(0, dpToPx(4), 0, 0)
            }
            row.addView(TextView(this).apply {
                text = label
                textSize = 10f
                typeface = Typeface.DEFAULT_BOLD
                setTextColor(Color.parseColor("#B3FFFFFF"))
            })
            val valueLabel = TextView(this).apply {
                text = String.format(Locale.US, "%.2f Hz", initialValue)
                textSize = 10.5f
                typeface = Typeface.DEFAULT_BOLD
                setTextColor(Color.parseColor("#FFFFD60A"))
            }
            row.addView(valueLabel,
                LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.WRAP_CONTENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                ).apply { marginStart = dpToPx(6) }
            )
            val seekBar = SeekBar(this).apply {
                max = maxProgress
                progress = progressFromValue(initialValue).coerceIn(0, maxProgress)
                layoutParams = LinearLayout.LayoutParams(
                    dpToPx(180),
                    LinearLayout.LayoutParams.WRAP_CONTENT
                )
                setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                    override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                        if (!fromUser) return
                        val value = valueFromProgress(progress)
                        valueLabel.text = String.format(Locale.US, "%.2f Hz", value)
                        onValueChanged(value)
                    }
                    override fun onStartTrackingTouch(seekBar: SeekBar?) {}
                    override fun onStopTrackingTouch(seekBar: SeekBar?) {}
                })
            }
            layoutDebugManualControls.addView(row)
            layoutDebugManualControls.addView(seekBar)
            return seekBar
        }

        seekFcWideYaw = addFcSliderRow("Wide Yaw fc", fcWideYaw) { v ->
            fcWideYaw = v
            if (::renderer.isInitialized) renderer.setEisFcWide(fcWideYaw, fcWidePitch, fcWideRoll)
            saveUiSettings()
        }
        seekFcWidePitch = addFcSliderRow("Wide Pitch fc", fcWidePitch) { v ->
            fcWidePitch = v
            if (::renderer.isInitialized) renderer.setEisFcWide(fcWideYaw, fcWidePitch, fcWideRoll)
            saveUiSettings()
        }
        seekFcUltraYaw = addFcSliderRow("Ultra Yaw fc", fcUltraYaw) { v ->
            fcUltraYaw = v
            if (::renderer.isInitialized) renderer.setEisFcUltra(fcUltraYaw, fcUltraPitch, fcUltraRoll)
            saveUiSettings()
        }
        seekFcUltraPitch = addFcSliderRow("Ultra Pitch fc", fcUltraPitch) { v ->
            fcUltraPitch = v
            if (::renderer.isInitialized) renderer.setEisFcUltra(fcUltraYaw, fcUltraPitch, fcUltraRoll)
            saveUiSettings()
        }
        seekFcWideRoll = addFcSliderRow("Wide Roll fc", fcWideRoll) { v ->
            fcWideRoll = v
            if (::renderer.isInitialized) renderer.setEisFcWide(fcWideYaw, fcWidePitch, fcWideRoll)
            saveUiSettings()
        }
        seekFcUltraRoll = addFcSliderRow("Ultra Roll fc", fcUltraRoll) { v ->
            fcUltraRoll = v
            if (::renderer.isInitialized) renderer.setEisFcUltra(fcUltraYaw, fcUltraPitch, fcUltraRoll)
            saveUiSettings()
        }

        // Per-lens rolling-shutter calibration sliders (0.00 … +2.50, step 0.05).
        fun rsFactorToProgress(value: Float): Int {
            return (((value - RS_FACTOR_MIN) / RS_FACTOR_STEP).roundToInt())
                .coerceIn(0, RS_FACTOR_STEPS)
        }
        fun addRsFactorSliderRow(
            label: String,
            initialValue: Float,
            onValueChanged: (Float) -> Unit
        ): SeekBar {
            val row = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = Gravity.CENTER_VERTICAL
                setPadding(0, dpToPx(4), 0, 0)
            }
            row.addView(TextView(this).apply {
                text = label
                textSize = 10f
                typeface = Typeface.DEFAULT_BOLD
                setTextColor(Color.parseColor("#B3FFFFFF"))
            })
            val valueLabel = TextView(this).apply {
                text = String.format(Locale.US, "%.2f", initialValue)
                textSize = 10.5f
                typeface = Typeface.DEFAULT_BOLD
                setTextColor(Color.parseColor("#FFFFD60A"))
            }
            row.addView(valueLabel,
                LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.WRAP_CONTENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                ).apply { marginStart = dpToPx(6) }
            )
            val seekBar = SeekBar(this).apply {
                max = RS_FACTOR_STEPS
                progress = rsFactorToProgress(initialValue)
                layoutParams = LinearLayout.LayoutParams(
                    dpToPx(180),
                    LinearLayout.LayoutParams.WRAP_CONTENT
                )
                setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                    override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                        if (!fromUser) return
                        val value = (RS_FACTOR_MIN + progress * RS_FACTOR_STEP)
                            .coerceIn(RS_FACTOR_MIN, RS_FACTOR_MAX)
                        valueLabel.text = String.format(Locale.US, "%.2f", value)
                        onValueChanged(value)
                    }
                    override fun onStartTrackingTouch(seekBar: SeekBar?) {}
                    override fun onStopTrackingTouch(seekBar: SeekBar?) {}
                })
            }
            layoutDebugManualControls.addView(row)
            layoutDebugManualControls.addView(seekBar)
            return seekBar
        }

        seekWideRsFactor = addRsFactorSliderRow("Wide RS factor", wideRsFactor) { v ->
            wideRsFactor = v
            if (::renderer.isInitialized) renderer.setEisRsFactors(wideRsFactor, ultraRsFactor)
            saveUiSettings()
        }
        seekUltraRsFactor = addRsFactorSliderRow("Ultra RS factor", ultraRsFactor) { v ->
            ultraRsFactor = v
            if (::renderer.isInitialized) renderer.setEisRsFactors(wideRsFactor, ultraRsFactor)
            saveUiSettings()
        }

        layoutDebugPanel.layoutParams = (layoutDebugPanel.layoutParams as? LinearLayout.LayoutParams
            ?: LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )).apply {
            height = dpToPx(240)
            topMargin = dpToPx(6)
        }

        updateDebugPanelUi()
    }

    private fun updateDebugPanelUi() {
        if (!::layoutDebugPanel.isInitialized) return
        val activeGold = Color.parseColor("#FFFFD60A")
        val inactiveWhite = Color.parseColor("#CCFFFFFF")

        tvDebugHeader.text = if (isDebugPanelExpanded) "DEBUG ▾" else "DEBUG ▸"
        tvDebugHeader.setTextColor(if (isDebugPanelExpanded) activeGold else inactiveWhite)
        layoutDebugPanel.visibility = if (isDebugPanelExpanded) View.VISIBLE else View.GONE
        layoutDebugContent.visibility = if (isDebugPanelExpanded) View.VISIBLE else View.GONE

        if (::btnEisModeAuto.isInitialized && ::btnEisModeManual.isInitialized) {
            btnEisModeAuto.setTextColor(if (isEisAutoMode) activeGold else inactiveWhite)
            btnEisModeManual.setTextColor(if (!isEisAutoMode) activeGold else inactiveWhite)
        }
        if (::tvEisAutoValues.isInitialized) {
            tvEisAutoValues.text = autoEisValuesText()
            tvEisAutoValues.visibility = if (isEisAutoMode) View.VISIBLE else View.GONE
        }
        if (::layoutDebugManualControls.isInitialized) {
            layoutDebugManualControls.visibility = if (isEisAutoMode) View.GONE else View.VISIBLE
        }

        btnDebugEis.text = if (isEisEnabled) "EIS: ON" else "EIS: OFF"
        btnDebugEis.setTextColor(if (isEisEnabled) activeGold else inactiveWhite)

        btnRollTestOff.setTextColor(
            if (selectedRollTestMode == SmoothGlRenderer.RollTestMode.OFF) activeGold else inactiveWhite
        )
        btnRollTestPlus.setTextColor(
            if (selectedRollTestMode == SmoothGlRenderer.RollTestMode.PLUS_15) activeGold else inactiveWhite
        )
        btnRollTestMinus.setTextColor(
            if (selectedRollTestMode == SmoothGlRenderer.RollTestMode.MINUS_15) activeGold else inactiveWhite
        )
        if (::btnRollSignNormal.isInitialized) {
            btnRollSignNormal.setTextColor(if (!selectedRollSignFlip) activeGold else inactiveWhite)
        }
        if (::btnRollSignFlip.isInitialized) {
            btnRollSignFlip.setTextColor(if (selectedRollSignFlip) activeGold else inactiveWhite)
        }

        if (::btnDebugRsV2.isInitialized) {
            btnDebugRsV2.text = if (isRsV2Enabled) "RS v2: ON" else "RS v2: OFF"
            btnDebugRsV2.setTextColor(if (isRsV2Enabled) activeGold else inactiveWhite)
        }

        // FC sliders
        if (::seekFcWideYaw.isInitialized) {
            seekFcWideYaw.progress = fcToProgress(fcWideYaw)
        }
        if (::seekFcWidePitch.isInitialized) {
            seekFcWidePitch.progress = fcToProgress(fcWidePitch)
        }
        if (::seekFcWideRoll.isInitialized) {
            seekFcWideRoll.progress = fcToProgress(fcWideRoll)
        }
        if (::seekFcUltraYaw.isInitialized) {
            seekFcUltraYaw.progress = fcToProgress(fcUltraYaw)
        }
        if (::seekFcUltraPitch.isInitialized) {
            seekFcUltraPitch.progress = fcToProgress(fcUltraPitch)
        }
        if (::seekFcUltraRoll.isInitialized) {
            seekFcUltraRoll.progress = fcToProgress(fcUltraRoll)
        }
        if (::seekWideRsFactor.isInitialized) {
            seekWideRsFactor.progress = (((wideRsFactor - RS_FACTOR_MIN) / RS_FACTOR_STEP)
                .roundToInt()).coerceIn(0, RS_FACTOR_STEPS)
        }
        if (::seekUltraRsFactor.isInitialized) {
            seekUltraRsFactor.progress = (((ultraRsFactor - RS_FACTOR_MIN) / RS_FACTOR_STEP)
                .roundToInt()).coerceIn(0, RS_FACTOR_STEPS)
        }
    }

    private fun setEisEnabledState(enabled: Boolean) {
        isEisEnabled = enabled
        if (::renderer.isInitialized) {
            renderer.updateEisEnabled(enabled)
        }
        if (::cameraController.isInitialized) {
            cameraController.setEisCaptureEnabled(enabled)
            cameraController.setEisCaptureTimingEnabled(enabled)
        }
        if (::renderer.isInitialized) {
            renderer.setEisCaptureTimingEnabled(enabled)
        }
        saveUiSettings()
        updateToolbarButtonsUi()
    }

    private fun setRollTestMode(mode: SmoothGlRenderer.RollTestMode) {
        selectedRollTestMode = mode
        if (::renderer.isInitialized) {
            renderer.setEisRollTestMode(mode)
        }
        saveUiSettings()
        updateDebugPanelUi()
    }

    private fun setRollSignFlip(flip: Boolean) {
        selectedRollSignFlip = flip
        if (::renderer.isInitialized) {
            renderer.setEisRollSignFlip(flip)
        }
        saveUiSettings()
        updateDebugPanelUi()
    }

    private fun setEisAutoMode(auto: Boolean) {
        if (isEisAutoMode == auto) return
        isEisAutoMode = auto
        applyEisSettingsToRenderer()
        saveUiSettings()
        updateDebugPanelUi()
    }

    private fun applyEisSettingsToRenderer() {
        if (!::renderer.isInitialized) return
        if (isEisAutoMode) {
            // Fixed effective values; Manual saved values are left untouched.
            renderer.setEisAutoMode(true)
            renderer.setEisRsFactors(
                SmoothGlRenderer.AUTO_RS_FACTOR,
                SmoothGlRenderer.AUTO_RS_FACTOR
            )
        } else {
            renderer.setEisAutoMode(false)
            renderer.setEisFcWide(fcWideYaw, fcWidePitch, fcWideRoll)
            renderer.setEisFcUltra(fcUltraYaw, fcUltraPitch, fcUltraRoll)
            renderer.setEisRsFactors(wideRsFactor, ultraRsFactor)
        }
    }

    private fun autoEisValuesText(): String {
        return String.format(
            Locale.US,
            "Wide fc  yaw %.2f  pitch %.2f  roll %.2f Hz\n" +
                "Ultra fc yaw %.2f  pitch %.2f  roll %.2f Hz\n" +
                "RS factor %.2f / %.2f",
            SmoothGlRenderer.AUTO_FC_WIDE_YAW_HZ,
            SmoothGlRenderer.AUTO_FC_WIDE_PITCH_HZ,
            SmoothGlRenderer.AUTO_FC_ROLL_HZ,
            SmoothGlRenderer.AUTO_FC_ULTRA_YAW_HZ,
            SmoothGlRenderer.AUTO_FC_ULTRA_PITCH_HZ,
            SmoothGlRenderer.AUTO_FC_ROLL_HZ,
            SmoothGlRenderer.AUTO_RS_FACTOR,
            SmoothGlRenderer.AUTO_RS_FACTOR
        )
    }

    private fun setRsV2Enabled(enabled: Boolean) {
        isRsV2Enabled = enabled
        if (enabled && abs(wideRsFactor - SmoothGlRenderer.LEGACY_WIDE_RS_FACTOR_DEFAULT) < 1e-4f &&
            abs(ultraRsFactor - SmoothGlRenderer.LEGACY_ULTRA_RS_FACTOR_DEFAULT) < 1e-4f
        ) {
            wideRsFactor = SmoothGlRenderer.WIDE_RS_FACTOR_DEFAULT
            ultraRsFactor = SmoothGlRenderer.ULTRA_RS_FACTOR_DEFAULT
        } else if (!enabled && abs(wideRsFactor - SmoothGlRenderer.WIDE_RS_FACTOR_DEFAULT) < 1e-4f &&
            abs(ultraRsFactor - SmoothGlRenderer.ULTRA_RS_FACTOR_DEFAULT) < 1e-4f
        ) {
            wideRsFactor = SmoothGlRenderer.LEGACY_WIDE_RS_FACTOR_DEFAULT
            ultraRsFactor = SmoothGlRenderer.LEGACY_ULTRA_RS_FACTOR_DEFAULT
        }
        if (::renderer.isInitialized) {
            renderer.setRsV2Enabled(enabled)
            applyEisSettingsToRenderer()
        }
        saveUiSettings()
        updateDebugPanelUi()
    }

    private fun setPowerSaveModeEnabled(enabled: Boolean) {
        isPowerSaveModeEnabled = enabled
        if (::cameraController.isInitialized) {
            cameraController.setPowerSaveModeEnabled(enabled)
        }
        if (::btnPowerSave.isInitialized && btnPowerSave.isChecked != enabled) {
            btnPowerSave.isChecked = enabled
        }
        saveUiSettings()
    }

    private fun setActionModeEnabled(enabled: Boolean) {
        if (enabled == isActionModeEnabled) return

        if (enabled) {
            // Save current state before entering Action Mode
            savedZoomBeforeActionMode = displayedZoom.coerceIn(
                if (cameraController.ultrawideCameraId != null) SmoothGlRenderer.MIN_ZOOM else 1.0f,
                if (isPhotoMode) SmoothGlRenderer.MAX_PHOTO_ZOOM else SmoothGlRenderer.MAX_VIDEO_ZOOM
            )
            savedIsPhotoModeBeforeAction = isPhotoMode
            savedPowerSaveBeforeAction = isPowerSaveModeEnabled

            // Switch to video mode if in photo mode
            if (isPhotoMode) {
                switchPhotoOrVideoMode(photo = false)
            }

            // Enable EIS for maximum Action Mode stabilization (Limiter v2.1 is always ON)
            if (!isEisEnabled) setEisEnabledState(true)

            isActionModeEnabled = true

            // Hide regular zoom controls completely without leaving overlapping footprint
            zoomControlView.setEnabled(false)
            zoomControlView.visibility = View.GONE

            // Show Action Mode badge (fixed 22mm / 1.375x crop)
            layoutActionModeBar.visibility = View.VISIBLE
            tvActionModeBadge.text = "ACTION 22mm (1.375x)"

            // Set up Action Mode post-stabilization callbacks
            renderer.setActionModeRecordingCallbacks(
                onStart = { },
                onStop = { rawPath ->
                    // Start post-stabilization on background thread
                    startActionModePostStabilization(rawPath)
                }
            )

            // Arm renderer first (waits for first valid stUltra frame before switching & closing Wide),
            // then instruct Camera2Controller to open/stream UltraSlot first.
            if (::renderer.isInitialized) {
                renderer.setActionModeEnabled(true, SmoothGlRenderer.ACTION_MODE_CROP_SCALE)
            }
            if (::cameraController.isInitialized) {
                cameraController.setActionModeEnabled(true, zoomOverride = savedZoomBeforeActionMode)
            }
        } else {
            isActionModeEnabled = false

            // Hide Action Mode badge and restore regular zoom controls
            layoutActionModeBar.visibility = View.GONE
            zoomControlView.setEnabled(true)
            zoomControlView.visibility = if (isCalibrationMode) View.GONE else View.VISIBLE

            // Restore target zoom saved before entering Action Mode (e.g. 1.0f)
            manualTargetZoom = savedZoomBeforeActionMode.coerceIn(
                if (cameraController.ultrawideCameraId != null) SmoothGlRenderer.MIN_ZOOM else 1.0f,
                if (isPhotoMode) SmoothGlRenderer.MAX_PHOTO_ZOOM else SmoothGlRenderer.MAX_VIDEO_ZOOM
            )
            zoomControlView.syncExternalZoom(manualTargetZoom, showHud = true)

            // Unblock & wake WideSlot (ID 0) FIRST when target >= 1.0x, and keep displaying
            // Ultra until the first valid Wide frame arrives so preview never freezes or goes blank.
            if (::cameraController.isInitialized) {
                cameraController.setActionModeEnabled(false, zoomOverride = manualTargetZoom)
            }
            if (::renderer.isInitialized) {
                renderer.setActionModeEnabled(
                    false,
                    SmoothGlRenderer.ACTION_MODE_CROP_SCALE,
                    targetZoomAfterExit = manualTargetZoom
                )
            }

            // Restore photo mode if it was active before
            if (savedIsPhotoModeBeforeAction && !isPhotoMode) {
                switchPhotoOrVideoMode(photo = true)
            }
        }

        updateToolbarButtonsUi()
        saveUiSettings()
    }

    private fun fcToProgress(fc: Float): Int {
        return ((fc - 0.1f) / 0.05f).roundToInt().coerceIn(0, 48)
    }

    @SuppressLint("ClickableViewAccessibility")
    private fun setupPreviewGestures() {
        scaleGestureDetector = ScaleGestureDetector(
            this,
            object : ScaleGestureDetector.SimpleOnScaleGestureListener() {
                override fun onScaleBegin(detector: ScaleGestureDetector): Boolean {
                    if (isCalibrationMode) return false
                    manualTargetZoom = renderer.renderedZoom
                    renderer.setUserDraggingZoom(true)
                    cameraController.setUserDraggingZoom(true)
                    cameraController.cancelPresetAnimation(
                        renderer.getZoomAnimGeneration(),
                        "pinch"
                    )
                    return true
                }

                override fun onScale(detector: ScaleGestureDetector): Boolean {
                    if (isCalibrationMode || !detector.isInProgress) return false
                    val minZ = if (cameraController.ultrawideCameraId != null) {
                        SmoothGlRenderer.MIN_ZOOM
                    } else {
                        1.0f
                    }
                    val maxZ = if (isPhotoMode) SmoothGlRenderer.MAX_PHOTO_ZOOM else SmoothGlRenderer.MAX_VIDEO_ZOOM
                    manualTargetZoom = (manualTargetZoom * detector.scaleFactor)
                        .coerceIn(minZ, maxZ)
                    zoomControlView.syncExternalZoom(manualTargetZoom, showHud = true)
                    maybeSwitchHotSwapLens(manualTargetZoom)
                    renderer.setManualZoom(manualTargetZoom)
                    cameraController.onZoomTargetChanged(
                        manualTargetZoom,
                        animationGeneration = renderer.getZoomAnimGeneration()
                    )
                    return true
                }

                override fun onScaleEnd(detector: ScaleGestureDetector) {
                    cameraController.setUserDraggingZoom(false)
                    renderer.setUserDraggingZoom(false)
                }
            }
        )

        tapGestureDetector = GestureDetector(
            this,
            object : GestureDetector.SimpleOnGestureListener() {
                override fun onDown(e: MotionEvent): Boolean = true

                override fun onSingleTapUp(e: MotionEvent): Boolean {
                    if (scaleGestureDetector.isInProgress) return false
                    if (glSurfaceView.width <= 0 || glSurfaceView.height <= 0) return false

                    if (layoutEvPanel.visibility == View.VISIBLE) {
                        layoutEvPanel.visibility = View.GONE
                        updateToolbarButtonsUi()
                    }
                    if (layoutPhotoOutputOptions.visibility == View.VISIBLE) {
                        layoutPhotoOutputOptions.visibility = View.GONE
                    }
                    zoomControlView.collapseIfExpanded()

                    val indicatorX = glSurfaceView.left + e.x
                    val indicatorY = glSurfaceView.top + e.y
                    focusIndicatorView.showFocusAt(indicatorX, indicatorY)

                    val normX = (e.x / glSurfaceView.width.toFloat()).coerceIn(0f, 1f)
                    val normY = (e.y / glSurfaceView.height.toFloat()).coerceIn(0f, 1f)
                    val activeZoom = if (isCalibrationMode) 1.0f else renderer.renderedZoom
                    val ultraScale = renderer.getCurrentEffectiveUltraScale(activeZoom)

                    cameraController.triggerTapToFocusAndMetering(
                        normX = normX,
                        normY = normY,
                        currentZoom = activeZoom,
                        ultraToWideScaleRatio = ultraScale
                    )
                    return true
                }
            }
        )

        glSurfaceView.setOnTouchListener { _, event ->
            val scaleHandled = if (!isActionModeEnabled) scaleGestureDetector.onTouchEvent(event) else false
            val tapHandled = if (!scaleGestureDetector.isInProgress && event.pointerCount == 1) {
                tapGestureDetector.onTouchEvent(event)
            } else {
                false
            }
            scaleHandled || tapHandled || true
        }
    }

    private fun setupTopToolbarAndPanels() {
        btnGrid.setOnClickListener {
            isGridEnabled = !isGridEnabled
            gridOverlayView.visibility = if (isGridEnabled) View.VISIBLE else View.GONE
            updateToolbarButtonsUi()
        }

        btnTorch.setOnClickListener {
            isTorchEnabled = !isTorchEnabled
            cameraController.setTorchEnabled(isTorchEnabled)
            updateToolbarButtonsUi()
        }

        btnEv.setOnClickListener {
            if (isCalibrationMode || isPhotoMode) return@setOnClickListener
            val showEv = layoutEvPanel.visibility != View.VISIBLE
            if (showEv) {
                layoutVideoProPanel.visibility = View.GONE
            }
            layoutEvPanel.visibility = if (showEv) View.VISIBLE else View.GONE
            updateToolbarButtonsUi()
        }

        btnCalib.setOnClickListener {
            setParallaxMode(
                if (parallaxMode == ParallaxMode.STATIC_CALIBRATION) {
                    ParallaxMode.NONE
                } else {
                    ParallaxMode.STATIC_CALIBRATION
                }
            )
        }

        btnCheckParallax.setOnClickListener {
            setParallaxMode(
                if (parallaxMode == ParallaxMode.AUTO_CHECK) {
                    ParallaxMode.NONE
                } else {
                    ParallaxMode.AUTO_CHECK
                }
            )
        }

        btnResolution.setOnClickListener {
            if (videoRecorder.isRecording) return@setOnClickListener
            selectedStreamSize = if (selectedStreamSize == Camera2Controller.SIZE_1080P) {
                Camera2Controller.SIZE_720P
            } else {
                Camera2Controller.SIZE_1080P
            }
            updateToolbarButtonsUi()
            saveUiSettings()
            cameraController.reconfigureVideoStream(selectedStreamSize, selectedFps)
        }

        btnFps.setOnClickListener {
            if (videoRecorder.isRecording) return@setOnClickListener
            selectedFps = if (selectedFps == Camera2Controller.DEFAULT_FPS) {
                Camera2Controller.FPS_24
            } else {
                Camera2Controller.DEFAULT_FPS
            }
            renderer.setTargetFps(selectedFps)
            updateToolbarButtonsUi()
            saveUiSettings()
            cameraController.reconfigureVideoStream(selectedStreamSize, selectedFps)
        }

        btnEis.setOnClickListener {
            if (videoRecorder.isRecording) return@setOnClickListener
            setEisEnabledState(!isEisEnabled)
        }

        btnZoomCurve.setOnClickListener {
            val show = layoutZoomCurvePanel.visibility != View.VISIBLE
            layoutZoomCurvePanel.visibility = if (show) View.VISIBLE else View.GONE
            if (show) {
                layoutEvPanel.visibility = View.GONE
                layoutVideoProPanel.visibility = View.GONE
                zoomCurveEditorView.setEasing(zoomEasing)
            }
            updateToolbarButtonsUi()
        }
        zoomCurveEditorView.onEasingChanged = { easing ->
            zoomEasing = easing
            if (::renderer.isInitialized) renderer.setZoomEasing(easing)
        }
        zoomCurveEditorView.onEasingCommitted = { easing ->
            zoomEasing = easing
            if (::renderer.isInitialized) renderer.setZoomEasing(easing)
            saveZoomEasingToPrefs(easing)
        }
        seekZoomDuration.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                if (!fromUser) return
                val durationMs = ZOOM_ANIM_DURATION_MIN_MS + progress * ZOOM_ANIM_DURATION_STEP_MS
                applyZoomAnimDuration(durationMs, persist = true)
            }

            override fun onStartTrackingTouch(seekBar: SeekBar?) {}

            override fun onStopTrackingTouch(seekBar: SeekBar?) {}
        })

        btnVideoPro.setOnClickListener {
            if (isPhotoMode) return@setOnClickListener
            val showVideoPro = layoutVideoProPanel.visibility != View.VISIBLE
            layoutVideoProPanel.visibility = if (showVideoPro) View.VISIBLE else View.GONE
            if (showVideoPro) {
                layoutEvPanel.visibility = View.GONE
                lastVideoProLensIsUltra = displayedZoom < 1.0f
                refreshActiveHardwareStepLists()
                updateVideoProPanelUi()
            }
            updateToolbarButtonsUi()
        }

        btnActionMode.setOnClickListener {
            if (cameraController.ultrawideCameraId == null) {
                Toast.makeText(this, "Ultrawide camera not available", Toast.LENGTH_SHORT).show()
                return@setOnClickListener
            }
            setActionModeEnabled(!isActionModeEnabled)
        }

        btnLogRecord.setOnClickListener {
            if (videoRecorder.isRecording) return@setOnClickListener
            if (isLogRecording) {
                stopLogRecording()
            } else {
                startLogRecording()
            }
        }

        btnCalibClose.setOnClickListener {
            setParallaxMode(ParallaxMode.NONE)
        }

        // EV Pro Ruler Bar (-2.0 .. +2.0 EV, step 0.1)
        rulerEv.configure(
            count = 41,
            initialIndex = 20,
            majorStep = 5,
            zeroIndex = 20,
            labels = mapOf(
                0 to "-2",
                10 to "-1",
                20 to "0",
                30 to "+1",
                40 to "+2"
            )
        )
        btnEvReset.setOnClickListener {
            currentEvStops = 0.0f
            rulerEv.setSelectedIndex(20, notify = false)
            cameraController.setExposureCompensationEv(0.0f)
            updateEvLabel()
            updateToolbarButtonsUi()
        }
        rulerEv.onIndexChanged = { index, fromUser ->
            if (fromUser) {
                currentEvStops = ((index - 20) * 0.1f).coerceIn(-2.0f, 2.0f)
                cameraController.setExposureCompensationEv(currentEvStops)
                updateEvLabel()
                updateToolbarButtonsUi()
            }
        }
        updateEvLabel()

        // Dedicated 2-Point Calibration Mode Panel with separate [Titik Terjauh] and [Titik Terdekat] tabs
        tabCalibFar = TextView(this).apply {
            text = "Titik Terjauh"
            textSize = 12f
            typeface = Typeface.DEFAULT_BOLD
            gravity = Gravity.CENTER
            setBackgroundResource(R.drawable.bg_status_pill)
            setPadding(dpToPx(8), dpToPx(8), dpToPx(8), dpToPx(8))
            isClickable = true
            isFocusable = true
        }
        tabCalibNear = TextView(this).apply {
            text = "Titik Terdekat"
            textSize = 12f
            typeface = Typeface.DEFAULT_BOLD
            gravity = Gravity.CENTER
            setBackgroundResource(R.drawable.bg_status_pill)
            setPadding(dpToPx(8), dpToPx(8), dpToPx(8), dpToPx(8))
            isClickable = true
            isFocusable = true
        }
        layoutCalibTabRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply {
                topMargin = dpToPx(8)
            }
            addView(
                tabCalibFar,
                LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f).apply {
                    marginEnd = dpToPx(8)
                }
            )
            addView(
                tabCalibNear,
                LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
            )
        }
        layoutCalibPanel.addView(layoutCalibTabRow, 2)

        tvCalibGuide = TextView(this).apply {
            textSize = 10.5f
            setTextColor(Color.parseColor("#CCFFFFFF"))
            gravity = Gravity.START
            setLineSpacing(0f, 1.05f)
            setPadding(0, dpToPx(6), 0, 0)
        }
        layoutCalibPanel.addView(tvCalibGuide, 3)

        btnSetFarPoint.text = "Kunci Acuan Titik Terjauh"
        btnSetFarPoint.setTextColor(Color.parseColor("#FFFFD60A"))

        tabCalibFar.setOnClickListener {
            selectCalibrationTab(isFar = true)
        }
        tabCalibNear.setOnClickListener {
            selectCalibrationTab(isFar = false)
        }

        btnCalibReset.setOnClickListener {
            savedCalibration = ParallaxCalibration()
            saveCalibrationToPrefs(savedCalibration)
            renderer.calibration = savedCalibration
            cameraController.updateCalibrationConstraints(savedCalibration)
            applyActiveCalibTabToSliders()
            updateCalibSavedSummary()
            updateCalibFocusIndicator()
            Toast.makeText(this, "Kalibrasi direset ke default.", Toast.LENGTH_SHORT).show()
        }

        val calibSliderListener = object : SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                if (!fromUser) return
                val offsetX = ((seekOffsetX.progress - 250) * 0.001f).coerceIn(-0.25f, 0.25f)
                val offsetY = ((seekOffsetY.progress - 250) * 0.001f).coerceIn(-0.25f, 0.25f)
                val scale = (1.45f + seekFovScale.progress * 0.001f).coerceIn(1.45f, 1.95f)

                savedCalibration = if (isCalibFarTabActive) {
                    savedCalibration.copy(
                        farOffsetX = offsetX,
                        farOffsetY = offsetY,
                        farScale = scale
                    )
                } else {
                    savedCalibration.copy(
                        nearOffsetX = offsetX,
                        nearOffsetY = offsetY,
                        nearScale = scale
                    )
                }
                saveCalibrationToPrefs(savedCalibration)
                renderer.calibration = savedCalibration
                cameraController.updateCalibrationConstraints(savedCalibration)
                renderer.updateCalibrationSliders(offsetX, offsetY, scale)
                updateCalibSliderLabels(offsetX, offsetY, scale)
                updateCalibFocusIndicator()
            }

            override fun onStartTrackingTouch(seekBar: SeekBar?) {}
            override fun onStopTrackingTouch(seekBar: SeekBar?) {}
        }

        seekOffsetX.setOnSeekBarChangeListener(calibSliderListener)
        seekOffsetY.setOnSeekBarChangeListener(calibSliderListener)
        seekFovScale.setOnSeekBarChangeListener(calibSliderListener)

        btnSetFarPoint.setOnClickListener {
            val offsetX = ((seekOffsetX.progress - 250) * 0.001f).coerceIn(-0.25f, 0.25f)
            val offsetY = ((seekOffsetY.progress - 250) * 0.001f).coerceIn(-0.25f, 0.25f)
            val scale = (1.45f + seekFovScale.progress * 0.001f).coerceIn(1.45f, 1.95f)
            // Kunci diopter dari smoothedDiopter saat tombol ditekan.
            val diopter = currentCalibrationDiopter()
            val isFar = isCalibFarTabActive
            savedCalibration = if (isFar) {
                savedCalibration.copy(
                    farDiopter = diopter,
                    farOffsetX = offsetX,
                    farOffsetY = offsetY,
                    farScale = scale
                )
            } else {
                savedCalibration.copy(
                    nearDiopter = diopter,
                    nearOffsetX = offsetX,
                    nearOffsetY = offsetY,
                    nearScale = scale
                )
            }
            saveCalibrationToPrefs(savedCalibration)
            renderer.calibration = savedCalibration
            cameraController.updateCalibrationConstraints(savedCalibration)
            renderer.updateCalibrationSliders(offsetX, offsetY, scale)
            updateCalibSavedSummary()
            updateCalibFocusIndicator()
            val label = if (isFar) "Acuan Titik Terjauh" else "Acuan Titik Terdekat"
            Toast.makeText(
                this,
                String.format(Locale.US, "%s dikunci (%.2f D)", label, diopter),
                Toast.LENGTH_SHORT
            ).show()
        }

        selectCalibrationTab(isFar = true)
        updateCalibSavedSummary()
        updateCalibFocusIndicator()
    }

    private fun setupModeSwitcherAndPhotoProPanel() {
        btnModePhoto.setOnClickListener {
            switchPhotoOrVideoMode(photo = true)
        }
        btnModeVideo.setOnClickListener {
            switchPhotoOrVideoMode(photo = false)
        }

        btnPhotoOutput.setOnClickListener {
            if (!isPhotoMode || isCalibrationMode) return@setOnClickListener
            layoutPhotoOutputOptions.visibility =
                if (layoutPhotoOutputOptions.visibility == View.VISIBLE) View.GONE else View.VISIBLE
        }
        val selectRatio: (PhotoOutputRatio) -> Unit = { ratio ->
            selectedPhotoOutputRatio = ratio
            viewfinderMaskView.setPhotoOutputRatio(ratio)
            layoutPhotoOutputOptions.visibility = View.GONE
            updatePhotoOutputUi()
        }
        optRatio4_3.setOnClickListener { selectRatio(PhotoOutputRatio.RATIO_4_3) }
        optRatio9_16.setOnClickListener { selectRatio(PhotoOutputRatio.RATIO_9_16) }
        optRatio1_1.setOnClickListener { selectRatio(PhotoOutputRatio.RATIO_1_1) }
        optRatio21_9.setOnClickListener { selectRatio(PhotoOutputRatio.RATIO_21_9) }

        tabProFocus.setOnClickListener {
            if (displayedZoom < 1.0f) return@setOnClickListener
            activeProTab = ProParamTab.FOCUS
            updatePhotoProPanelUi()
            saveUiSettings()
        }
        tabProShutter.setOnClickListener {
            activeProTab = ProParamTab.SHUTTER
            updatePhotoProPanelUi()
            saveUiSettings()
        }
        tabProIso.setOnClickListener {
            activeProTab = ProParamTab.ISO
            updatePhotoProPanelUi()
            saveUiSettings()
        }
        tabProWb.setOnClickListener {
            activeProTab = ProParamTab.WB
            updatePhotoProPanelUi()
            saveUiSettings()
        }

        btnProAuto.setOnClickListener {
            if (activeProTab == ProParamTab.FOCUS && displayedZoom < 1.0f) return@setOnClickListener
            when (activeProTab) {
                ProParamTab.FOCUS -> {
                    manualFocusIndex = 0
                    cameraController.setManualFocusDistance(null)
                }
                ProParamTab.SHUTTER -> {
                    manualShutterIndex = 0
                    cameraController.setManualExposureTimeNs(null)
                }
                ProParamTab.ISO -> {
                    manualIsoIndex = 0
                    cameraController.setManualIso(null)
                }
                ProParamTab.WB -> {
                    manualWbIndex = 0
                    cameraController.setManualWhiteBalanceKelvin(null)
                }
            }
            updatePhotoProPanelUi()
            saveUiSettings()
        }

        rulerPhotoPro.onIndexChanged = { index, fromUser ->
            if (fromUser) {
                applyPhotoProRulerIndex(index)
            }
        }

        setupVideoProPanel()
    }

    private fun setupVideoProPanel() {
        tabVideoProFocus.setOnClickListener {
            if (displayedZoom < 1.0f) return@setOnClickListener
            activeVideoProTab = ProParamTab.FOCUS
            updateVideoProPanelUi()
            saveUiSettings()
        }
        tabVideoProShutter.setOnClickListener {
            activeVideoProTab = ProParamTab.SHUTTER
            updateVideoProPanelUi()
            saveUiSettings()
        }
        tabVideoProIso.setOnClickListener {
            activeVideoProTab = ProParamTab.ISO
            updateVideoProPanelUi()
            saveUiSettings()
        }
        tabVideoProWb.setOnClickListener {
            activeVideoProTab = ProParamTab.WB
            updateVideoProPanelUi()
            saveUiSettings()
        }

        btnVideoProAuto.setOnClickListener {
            if (activeVideoProTab == ProParamTab.FOCUS && displayedZoom < 1.0f) return@setOnClickListener
            when (activeVideoProTab) {
                ProParamTab.FOCUS -> {
                    videoManualFocusIndex = 0
                    cameraController.setManualFocusDistance(null)
                }
                ProParamTab.SHUTTER -> {
                    videoManualShutterIndex = 0
                    cameraController.setManualExposureTimeNs(null)
                }
                ProParamTab.ISO -> {
                    videoManualIsoIndex = 0
                    cameraController.setManualIso(null)
                }
                ProParamTab.WB -> {
                    videoManualWbIndex = 0
                    cameraController.setManualWhiteBalanceKelvin(null)
                }
            }
            updateVideoProPanelUi()
            saveUiSettings()
        }

        rulerVideoPro.onIndexChanged = { index, fromUser ->
            if (fromUser) {
                applyVideoProRulerIndex(index)
            }
        }
    }

    private fun applyVideoProRulerIndex(index: Int) {
        when (activeVideoProTab) {
            ProParamTab.FOCUS -> {
                if (displayedZoom < 1.0f) return
                videoManualFocusIndex = index.coerceIn(0, FOCUS_MANUAL_STEPS)
                val diopter = if (videoManualFocusIndex == 0) {
                    null
                } else {
                    val frac = (videoManualFocusIndex - 1).toFloat() / (FOCUS_MANUAL_STEPS - 1).toFloat()
                    (frac * wideMinFocusDistance.coerceAtLeast(0f))
                }
                cameraController.setManualFocusDistance(diopter)
            }
            ProParamTab.SHUTTER -> {
                videoManualShutterIndex = index.coerceIn(0, activeShutterSteps.size)
                val expNs = if (videoManualShutterIndex == 0) null else activeShutterSteps[videoManualShutterIndex - 1].exposureNs
                cameraController.setManualExposureTimeNs(expNs)
            }
            ProParamTab.ISO -> {
                videoManualIsoIndex = index.coerceIn(0, activeIsoSteps.size)
                val iso = if (videoManualIsoIndex == 0) null else activeIsoSteps[videoManualIsoIndex - 1]
                cameraController.setManualIso(iso)
            }
            ProParamTab.WB -> {
                videoManualWbIndex = index.coerceIn(0, WB_STEP_COUNT)
                val kelvin = if (videoManualWbIndex == 0) null else (WB_MIN_KELVIN + (videoManualWbIndex - 1) * WB_STEP_KELVIN)
                cameraController.setManualWhiteBalanceKelvin(kelvin)
            }
        }
        updateVideoProHeaderAndTabsOnly()
        saveUiSettings()
    }

    private fun updateVideoProPanelUi() {
        val isUltra = displayedZoom < 1.0f

        when (activeVideoProTab) {
            ProParamTab.FOCUS -> {
                val count = FOCUS_MANUAL_STEPS + 1
                rulerVideoPro.configure(
                    count = count,
                    initialIndex = videoManualFocusIndex,
                    majorStep = 8,
                    labels = mapOf(
                        0 to "Auto",
                        1 to "∞",
                        count - 1 to "Macro"
                    )
                )
                rulerVideoPro.isEnabled = !isUltra
                rulerVideoPro.alpha = if (isUltra) 0.35f else 1.0f
                btnVideoProAuto.isEnabled = !isUltra
                btnVideoProAuto.alpha = if (isUltra) 0.35f else 1.0f
            }
            ProParamTab.SHUTTER -> {
                val count = activeShutterSteps.size + 1
                val labels = mutableMapOf(0 to "Auto")
                if (activeShutterSteps.isNotEmpty()) {
                    labels[1] = activeShutterSteps.first().label
                    val mid = 1 + activeShutterSteps.size / 2
                    if (mid in 2 until count - 1) {
                        labels[mid] = activeShutterSteps[mid - 1].label
                    }
                    labels[count - 1] = activeShutterSteps.last().label
                }
                rulerVideoPro.configure(
                    count = count,
                    initialIndex = videoManualShutterIndex,
                    majorStep = 2,
                    labels = labels
                )
                rulerVideoPro.isEnabled = true
                rulerVideoPro.alpha = 1.0f
                btnVideoProAuto.isEnabled = true
                btnVideoProAuto.alpha = 1.0f
            }
            ProParamTab.ISO -> {
                val count = activeIsoSteps.size + 1
                val labels = mutableMapOf(0 to "Auto")
                activeIsoSteps.forEachIndexed { idx, iso ->
                    labels[idx + 1] = iso.toString()
                }
                rulerVideoPro.configure(
                    count = count,
                    initialIndex = videoManualIsoIndex,
                    majorStep = 1,
                    labels = labels
                )
                rulerVideoPro.isEnabled = true
                rulerVideoPro.alpha = 1.0f
                btnVideoProAuto.isEnabled = true
                btnVideoProAuto.alpha = 1.0f
            }
            ProParamTab.WB -> {
                val count = WB_STEP_COUNT + 1
                rulerVideoPro.configure(
                    count = count,
                    initialIndex = videoManualWbIndex,
                    majorStep = 8,
                    labels = mapOf(
                        0 to "Auto",
                        10 to "3200K",
                        33 to "5500K",
                        count - 1 to "7500K"
                    )
                )
                rulerVideoPro.isEnabled = true
                rulerVideoPro.alpha = 1.0f
                btnVideoProAuto.isEnabled = true
                btnVideoProAuto.alpha = 1.0f
            }
        }
        updateVideoProHeaderAndTabsOnly()
    }

    private fun updateVideoProHeaderAndTabsOnly() {
        val isUltra = displayedZoom < 1.0f
        val activeGold = Color.parseColor("#FFFFD60A")
        val inactiveWhite = Color.parseColor("#CCFFFFFF")

        val focusSubText = when {
            isUltra -> "MF (Fixed)"
            videoManualFocusIndex == 0 -> "Auto"
            else -> {
                val frac = (videoManualFocusIndex - 1).toFloat() / (FOCUS_MANUAL_STEPS - 1).toFloat()
                String.format(Locale.US, "%.2fD", frac * wideMinFocusDistance.coerceAtLeast(0f))
            }
        }
        val shutterSubText = if (videoManualShutterIndex == 0 || videoManualShutterIndex > activeShutterSteps.size) {
            "Auto"
        } else {
            activeShutterSteps[videoManualShutterIndex - 1].label
        }
        val isoSubText = if (videoManualIsoIndex == 0 || videoManualIsoIndex > activeIsoSteps.size) {
            "Auto"
        } else {
            activeIsoSteps[videoManualIsoIndex - 1].toString()
        }
        val wbSubText = if (videoManualWbIndex == 0) {
            "Auto"
        } else {
            "${WB_MIN_KELVIN + (videoManualWbIndex - 1) * WB_STEP_KELVIN}K"
        }

        tvVideoProParamTitle.text = activeVideoProTab.name
        tvVideoProParamValue.text = when (activeVideoProTab) {
            ProParamTab.FOCUS -> focusSubText
            ProParamTab.SHUTTER -> shutterSubText
            ProParamTab.ISO -> isoSubText
            ProParamTab.WB -> wbSubText
        }
        tvVideoProParamValue.setTextColor(if (activeVideoProTab == ProParamTab.FOCUS && isUltra) inactiveWhite else activeGold)

        tabVideoProFocus.setTextColor(if (activeVideoProTab == ProParamTab.FOCUS) activeGold else inactiveWhite)
        tabVideoProShutter.setTextColor(if (activeVideoProTab == ProParamTab.SHUTTER) activeGold else inactiveWhite)
        tabVideoProIso.setTextColor(if (activeVideoProTab == ProParamTab.ISO) activeGold else inactiveWhite)
        tabVideoProWb.setTextColor(if (activeVideoProTab == ProParamTab.WB) activeGold else inactiveWhite)

        tabVideoProFocus.text = "FOCUS\n$focusSubText"
        tabVideoProShutter.text = "SHUTTER\n$shutterSubText"
        tabVideoProIso.text = "ISO\n$isoSubText"
        tabVideoProWb.text = "WB\n$wbSubText"
    }

    private fun switchPhotoOrVideoMode(photo: Boolean) {
        if (isPhotoMode == photo) return
        if (videoRecorder.isRecording) {
            Toast.makeText(
                this,
                "Hentikan rekaman sebelum pindah mode.",
                Toast.LENGTH_SHORT
            ).show()
            return
        }
        if (photo && isActionModeEnabled) {
            savedIsPhotoModeBeforeAction = false
            setActionModeEnabled(false)
        }
        isPhotoMode = photo
        zoomControlView.isVideoMode = !photo
        renderer.setPhotoModeEnabled(photo)
        cameraController.setPhotoModeActive(photo)

        // Apply correct manual settings for the target mode
        if (photo) {
            lastProLensIsUltra = displayedZoom < 1.0f
            refreshActiveHardwareStepLists()
            applyPhotoProIndicesToController()
        } else {
            lastVideoProLensIsUltra = displayedZoom < 1.0f
            refreshActiveHardwareStepLists()
            applyVideoProIndicesToController()
        }
        applyPhotoOrVideoModeUi()
        updateToolbarButtonsUi()
    }

    private fun applyPhotoProIndicesToController() {
        val diopter = if (manualFocusIndex == 0) null else {
            val frac = (manualFocusIndex - 1).toFloat() / (FOCUS_MANUAL_STEPS - 1).toFloat()
            (frac * wideMinFocusDistance.coerceAtLeast(0f))
        }
        cameraController.setManualFocusDistance(diopter)
        val expNs = if (manualShutterIndex == 0) null else activeShutterSteps[manualShutterIndex - 1].exposureNs
        cameraController.setManualExposureTimeNs(expNs)
        val iso = if (manualIsoIndex == 0) null else activeIsoSteps[manualIsoIndex - 1]
        cameraController.setManualIso(iso)
        val kelvin = if (manualWbIndex == 0) null else (WB_MIN_KELVIN + (manualWbIndex - 1) * WB_STEP_KELVIN)
        cameraController.setManualWhiteBalanceKelvin(kelvin)
    }

    private fun applyVideoProIndicesToController() {
        val diopter = if (videoManualFocusIndex == 0) null else {
            val frac = (videoManualFocusIndex - 1).toFloat() / (FOCUS_MANUAL_STEPS - 1).toFloat()
            (frac * wideMinFocusDistance.coerceAtLeast(0f))
        }
        cameraController.setManualFocusDistance(diopter)
        val expNs = if (videoManualShutterIndex == 0) null else activeShutterSteps[videoManualShutterIndex - 1].exposureNs
        cameraController.setManualExposureTimeNs(expNs)
        val iso = if (videoManualIsoIndex == 0) null else activeIsoSteps[videoManualIsoIndex - 1]
        cameraController.setManualIso(iso)
        val kelvin = if (videoManualWbIndex == 0) null else (WB_MIN_KELVIN + (videoManualWbIndex - 1) * WB_STEP_KELVIN)
        cameraController.setManualWhiteBalanceKelvin(kelvin)
    }

    private fun applyPhotoOrVideoModeUi() {
        val activeGold = Color.parseColor("#FFFFD60A")
        val inactiveWhite = Color.parseColor("#99FFFFFF")

        btnModePhoto.setTextColor(if (isPhotoMode) activeGold else inactiveWhite)
        btnModeVideo.setTextColor(if (isPhotoMode) inactiveWhite else activeGold)

        val videoControlsVisibility = if (isPhotoMode) View.GONE else View.VISIBLE
        btnResolution.visibility = videoControlsVisibility
        btnFps.visibility = videoControlsVisibility
        btnEv.visibility = videoControlsVisibility
        btnPhotoOutput.visibility = if (isPhotoMode) View.VISIBLE else View.GONE
        btnVideoPro.visibility = if (isPhotoMode) View.INVISIBLE else View.VISIBLE
        btnActionMode.visibility = if (isPhotoMode) View.INVISIBLE else View.VISIBLE
        btnLogRecord.visibility = View.VISIBLE

        if (isPhotoMode) {
            glSurfaceView.setPreviewAspectRatio(3, 4)
            gridOverlayView.setPreviewAspectRatio(3, 4)
            viewfinderMaskView.setPreviewAspectRatio(3, 4)
            viewfinderMaskView.setPhotoOutputRatio(selectedPhotoOutputRatio)
            viewfinderMaskView.visibility = if (isCalibrationMode) View.GONE else View.VISIBLE
            layoutEvPanel.visibility = View.GONE
            layoutVideoProPanel.visibility = View.GONE
            layoutPhotoProPanel.visibility = if (isCalibrationMode) View.GONE else View.VISIBLE
            layoutActionModeBar.visibility = View.GONE
            zoomControlView.setEnabled(true)
            zoomControlView.visibility = if (isCalibrationMode) View.GONE else View.VISIBLE
            updatePhotoProPanelUi()
            updatePhotoOutputUi()
        } else {
            glSurfaceView.setPreviewAspectRatio(9, 16)
            gridOverlayView.setPreviewAspectRatio(9, 16)
            viewfinderMaskView.visibility = View.GONE
            layoutPhotoOutputOptions.visibility = View.GONE
            layoutPhotoProPanel.visibility = View.GONE
            layoutVideoProPanel.visibility = View.GONE
            if (isActionModeEnabled) {
                zoomControlView.setEnabled(false)
                zoomControlView.visibility = View.GONE
                layoutActionModeBar.visibility = if (isCalibrationMode) View.GONE else View.VISIBLE
                // Action Mode badge text is fixed to "ACTION 1.3x (20mm)"
                tvActionModeBadge.text = "ACTION 1.3x (20mm)"
            } else {
                layoutActionModeBar.visibility = View.GONE
                zoomControlView.setEnabled(true)
                zoomControlView.visibility = if (isCalibrationMode) View.GONE else View.VISIBLE
            }
        }
        updateRecordButtonUi(recording = videoRecorder.isRecording)
    }

    private fun updatePhotoOutputUi() {
        val isUltra = displayedZoom < 1.0f
        fun mpLabel(ratio: PhotoOutputRatio): String = when (ratio) {
            PhotoOutputRatio.RATIO_4_3 -> if (isUltra) "8 MP" else "12 MP"
            PhotoOutputRatio.RATIO_9_16 -> if (isUltra) "6 MP" else "9 MP"
            PhotoOutputRatio.RATIO_1_1 -> if (isUltra) "6 MP" else "9 MP"
            PhotoOutputRatio.RATIO_21_9 -> if (isUltra) "4.6 MP" else "6.9 MP"
        }

        btnPhotoOutput.text = "${selectedPhotoOutputRatio.label} • ${mpLabel(selectedPhotoOutputRatio)}"

        val activeGold = Color.parseColor("#FFFFD60A")
        val inactiveWhite = Color.parseColor("#CCFFFFFF")
        val optionPairs = listOf(
            optRatio4_3 to PhotoOutputRatio.RATIO_4_3,
            optRatio9_16 to PhotoOutputRatio.RATIO_9_16,
            optRatio1_1 to PhotoOutputRatio.RATIO_1_1,
            optRatio21_9 to PhotoOutputRatio.RATIO_21_9
        )
        for ((view, ratio) in optionPairs) {
            view.text = "${ratio.label}\n${mpLabel(ratio)}"
            view.setTextColor(if (selectedPhotoOutputRatio == ratio) activeGold else inactiveWhite)
        }
    }

    private fun refreshActiveHardwareStepLists() {
        val isUltra = displayedZoom < 1.0f
        val expRange = if (isUltra) ultraExposureRange ?: wideExposureRange else wideExposureRange
        val filteredShutter = if (expRange != null) {
            STANDARD_SHUTTER_STEPS.filter { it.exposureNs in expRange.lower..expRange.upper }
        } else {
            STANDARD_SHUTTER_STEPS
        }
        val oldShutterNs = if (manualShutterIndex > 0 && manualShutterIndex <= activeShutterSteps.size) {
            activeShutterSteps[manualShutterIndex - 1].exposureNs
        } else {
            null
        }
        activeShutterSteps = if (filteredShutter.isNotEmpty()) filteredShutter else STANDARD_SHUTTER_STEPS
        if (oldShutterNs != null) {
            val matchedIdx = activeShutterSteps.indexOfFirst { it.exposureNs == oldShutterNs }
            manualShutterIndex = if (matchedIdx >= 0) matchedIdx + 1 else {
                val nearest = activeShutterSteps.indices.minByOrNull {
                    abs(activeShutterSteps[it].exposureNs - oldShutterNs)
                } ?: 0
                nearest + 1
            }
        }

        val isoRange = if (isUltra) ultraIsoRange ?: wideIsoRange else wideIsoRange
        val filteredIso = if (isoRange != null) {
            STANDARD_ISO_STEPS.filter { it in isoRange.lower..isoRange.upper }
        } else {
            STANDARD_ISO_STEPS
        }
        val oldIso = if (manualIsoIndex > 0 && manualIsoIndex <= activeIsoSteps.size) {
            activeIsoSteps[manualIsoIndex - 1]
        } else {
            null
        }
        activeIsoSteps = if (filteredIso.isNotEmpty()) filteredIso else STANDARD_ISO_STEPS
        if (oldIso != null) {
            val matchedIdx = activeIsoSteps.indexOf(oldIso)
            manualIsoIndex = if (matchedIdx >= 0) matchedIdx + 1 else {
                val nearest = activeIsoSteps.indices.minByOrNull {
                    abs(activeIsoSteps[it] - oldIso)
                } ?: 0
                nearest + 1
            }
        }
    }

    private fun applyPhotoProRulerIndex(index: Int) {
        when (activeProTab) {
            ProParamTab.FOCUS -> {
                if (displayedZoom < 1.0f) return
                manualFocusIndex = index.coerceIn(0, FOCUS_MANUAL_STEPS)
                val diopter = if (manualFocusIndex == 0) {
                    null
                } else {
                    val frac = (manualFocusIndex - 1).toFloat() / (FOCUS_MANUAL_STEPS - 1).toFloat()
                    (frac * wideMinFocusDistance.coerceAtLeast(0f))
                }
                cameraController.setManualFocusDistance(diopter)
            }
            ProParamTab.SHUTTER -> {
                manualShutterIndex = index.coerceIn(0, activeShutterSteps.size)
                val expNs = if (manualShutterIndex == 0) null else activeShutterSteps[manualShutterIndex - 1].exposureNs
                cameraController.setManualExposureTimeNs(expNs)
            }
            ProParamTab.ISO -> {
                manualIsoIndex = index.coerceIn(0, activeIsoSteps.size)
                val iso = if (manualIsoIndex == 0) null else activeIsoSteps[manualIsoIndex - 1]
                cameraController.setManualIso(iso)
            }
            ProParamTab.WB -> {
                manualWbIndex = index.coerceIn(0, WB_STEP_COUNT)
                val kelvin = if (manualWbIndex == 0) null else (WB_MIN_KELVIN + (manualWbIndex - 1) * WB_STEP_KELVIN)
                cameraController.setManualWhiteBalanceKelvin(kelvin)
            }
        }
        updatePhotoProHeaderAndTabsOnly()
        saveUiSettings()
    }

    private fun updatePhotoProPanelUi() {
        val isUltra = displayedZoom < 1.0f

        when (activeProTab) {
            ProParamTab.FOCUS -> {
                val count = FOCUS_MANUAL_STEPS + 1
                rulerPhotoPro.configure(
                    count = count,
                    initialIndex = manualFocusIndex,
                    majorStep = 8,
                    labels = mapOf(
                        0 to "Auto",
                        1 to "∞",
                        count - 1 to "Macro"
                    )
                )
                rulerPhotoPro.isEnabled = !isUltra
                rulerPhotoPro.alpha = if (isUltra) 0.35f else 1.0f
                btnProAuto.isEnabled = !isUltra
                btnProAuto.alpha = if (isUltra) 0.35f else 1.0f
            }
            ProParamTab.SHUTTER -> {
                val count = activeShutterSteps.size + 1
                val labels = mutableMapOf(0 to "Auto")
                if (activeShutterSteps.isNotEmpty()) {
                    labels[1] = activeShutterSteps.first().label
                    val mid = 1 + activeShutterSteps.size / 2
                    if (mid in 2 until count - 1) {
                        labels[mid] = activeShutterSteps[mid - 1].label
                    }
                    labels[count - 1] = activeShutterSteps.last().label
                }
                rulerPhotoPro.configure(
                    count = count,
                    initialIndex = manualShutterIndex,
                    majorStep = 2,
                    labels = labels
                )
                rulerPhotoPro.isEnabled = true
                rulerPhotoPro.alpha = 1.0f
                btnProAuto.isEnabled = true
                btnProAuto.alpha = 1.0f
            }
            ProParamTab.ISO -> {
                val count = activeIsoSteps.size + 1
                val labels = mutableMapOf(0 to "Auto")
                activeIsoSteps.forEachIndexed { idx, iso ->
                    labels[idx + 1] = iso.toString()
                }
                rulerPhotoPro.configure(
                    count = count,
                    initialIndex = manualIsoIndex,
                    majorStep = 1,
                    labels = labels
                )
                rulerPhotoPro.isEnabled = true
                rulerPhotoPro.alpha = 1.0f
                btnProAuto.isEnabled = true
                btnProAuto.alpha = 1.0f
            }
            ProParamTab.WB -> {
                val count = WB_STEP_COUNT + 1
                rulerPhotoPro.configure(
                    count = count,
                    initialIndex = manualWbIndex,
                    majorStep = 8,
                    labels = mapOf(
                        0 to "Auto",
                        10 to "3200K",
                        33 to "5500K",
                        count - 1 to "7500K"
                    )
                )
                rulerPhotoPro.isEnabled = true
                rulerPhotoPro.alpha = 1.0f
                btnProAuto.isEnabled = true
                btnProAuto.alpha = 1.0f
            }
        }
        updatePhotoProHeaderAndTabsOnly()
    }

    private fun updatePhotoProHeaderAndTabsOnly() {
        val isUltra = displayedZoom < 1.0f
        val activeGold = Color.parseColor("#FFFFD60A")
        val inactiveWhite = Color.parseColor("#CCFFFFFF")

        val focusSubText = when {
            isUltra -> "MF (Fixed)"
            manualFocusIndex == 0 -> "Auto"
            else -> {
                val frac = (manualFocusIndex - 1).toFloat() / (FOCUS_MANUAL_STEPS - 1).toFloat()
                String.format(Locale.US, "%.2fD", frac * wideMinFocusDistance.coerceAtLeast(0f))
            }
        }
        val shutterSubText = if (manualShutterIndex == 0 || manualShutterIndex > activeShutterSteps.size) {
            "Auto"
        } else {
            activeShutterSteps[manualShutterIndex - 1].label
        }
        val isoSubText = if (manualIsoIndex == 0 || manualIsoIndex > activeIsoSteps.size) {
            "Auto"
        } else {
            activeIsoSteps[manualIsoIndex - 1].toString()
        }
        val wbSubText = if (manualWbIndex == 0) {
            "Auto"
        } else {
            "${WB_MIN_KELVIN + (manualWbIndex - 1) * WB_STEP_KELVIN}K"
        }

        tabProFocus.text = "FOCUS\n$focusSubText"
        tabProFocus.isEnabled = !isUltra
        tabProFocus.alpha = if (isUltra) 0.35f else 1.0f
        tabProFocus.setTextColor(
            if (!isUltra && (activeProTab == ProParamTab.FOCUS || manualFocusIndex > 0)) activeGold else inactiveWhite
        )

        tabProShutter.text = "SHUTTER\n$shutterSubText"
        tabProShutter.setTextColor(
            if (activeProTab == ProParamTab.SHUTTER || manualShutterIndex > 0) activeGold else inactiveWhite
        )

        tabProIso.text = "ISO\n$isoSubText"
        tabProIso.setTextColor(
            if (activeProTab == ProParamTab.ISO || manualIsoIndex > 0) activeGold else inactiveWhite
        )

        tabProWb.text = "WB\n$wbSubText"
        tabProWb.setTextColor(
            if (activeProTab == ProParamTab.WB || manualWbIndex > 0) activeGold else inactiveWhite
        )

        tvProParamTitle.text = activeProTab.name
        tvProParamValue.text = when (activeProTab) {
            ProParamTab.FOCUS -> focusSubText
            ProParamTab.SHUTTER -> if (shutterSubText == "Auto") "Auto" else "${shutterSubText}s"
            ProParamTab.ISO -> isoSubText
            ProParamTab.WB -> wbSubText
        }
    }

    private fun setParallaxMode(mode: ParallaxMode) {
        if (mode == parallaxMode) return

        if (mode != ParallaxMode.NONE) {
            if (::videoRecorder.isInitialized && videoRecorder.isRecording) {
                Toast.makeText(
                    this,
                    "Hentikan rekaman sebelum masuk mode parallax.",
                    Toast.LENGTH_SHORT
                ).show()
                return
            }
            if (cameraController.ultrawideCameraId == null) {
                Toast.makeText(this, "Kamera Ultrawide tidak tersedia.", Toast.LENGTH_SHORT).show()
                return
            }
            if (operatingMode != Camera2Controller.OperatingMode.DUAL_ISP_INSTANT) {
                Toast.makeText(
                    this,
                    "Overlay 50/50 membutuhkan mode Dual-ISP aktif.",
                    Toast.LENGTH_SHORT
                ).show()
                return
            }
        }

        parallaxMode = mode
        val active = mode != ParallaxMode.NONE

        if (active) {
            layoutEvPanel.visibility = View.GONE
            layoutPhotoProPanel.visibility = View.GONE
            layoutVideoProPanel.visibility = View.GONE
            layoutPhotoOutputOptions.visibility = View.GONE
            viewfinderMaskView.visibility = View.GONE
            layoutBottomControls.visibility = View.GONE
            // Kanvas 4:3 penuh untuk onion-skin, sama seperti Photo Mode.
            glSurfaceView.setPreviewAspectRatio(3, 4)
            gridOverlayView.setPreviewAspectRatio(3, 4)
            layoutCalibPanel.visibility = View.VISIBLE

            // Mode statis selalu memakai tab aktif; mode cek tidak butuh tab.
            if (mode == ParallaxMode.STATIC_CALIBRATION) {
                selectCalibrationTab(isFar = isCalibFarTabActive)
            }
            applyCalibPanelModeUi()
            updateCalibFocusIndicator()
            updateCalibSavedSummary()
        } else {
            layoutCalibPanel.visibility = View.GONE
            layoutBottomControls.visibility = View.VISIBLE
            applyPhotoOrVideoModeUi()
        }

        cameraController.setCalibrationMode(active)
        renderer.setCalibrationModeEnabled(active, mode == ParallaxMode.AUTO_CHECK)
        mainHandler.removeCallbacks(calibStatusTicker)
        if (active) {
            mainHandler.post(calibStatusTicker)
        }
        updateToolbarButtonsUi()
        updateStatusUi()
        updateFocusStatusUi()
    }

    private fun applyCalibPanelModeUi() {
        if (!isCalibrationMode) {
            layoutCalibPanel.visibility = View.GONE
            return
        }
        layoutCalibPanel.visibility = View.VISIBLE

        val staticMode = parallaxMode == ParallaxMode.STATIC_CALIBRATION
        val editVisibility = if (staticMode) View.VISIBLE else View.GONE

        // Mode statis: semua kontrol edit tetap tampil dan stabil.
        // Mode cek otomatis: sembunyikan kontrol edit agar fokus ke pengujian gerak fokus.
        layoutCalibTabRow.visibility = editVisibility
        tvOffsetXLabel.visibility = editVisibility
        seekOffsetX.visibility = editVisibility
        tvOffsetYLabel.visibility = editVisibility
        seekOffsetY.visibility = editVisibility
        tvFovScaleLabel.visibility = editVisibility
        seekFovScale.visibility = editVisibility
        btnSetFarPoint.visibility = editVisibility
        btnCalibReset.visibility = editVisibility

        tvCalibGuide.visibility = View.VISIBLE
        if (!staticMode) {
            tvCalibGuide.text =
                "Cek Parallax otomatis: gerakkan fokus dari jauh ke dekat. " +
                    "Offset dan skala mengikuti tFocus secara real-time pada onion-skin."
        }
    }

    private fun selectCalibrationTab(isFar: Boolean) {
        isCalibFarTabActive = isFar
        val activeGold = Color.parseColor("#FFFFD60A")
        val inactiveWhite = Color.parseColor("#B3FFFFFF")
        tabCalibFar.setTextColor(if (isFar) activeGold else inactiveWhite)
        tabCalibFar.alpha = if (isFar) 1.0f else 0.65f
        tabCalibNear.setTextColor(if (!isFar) activeGold else inactiveWhite)
        tabCalibNear.alpha = if (!isFar) 1.0f else 0.65f

        btnSetFarPoint.text = if (isFar) {
            "Kunci Acuan Titik Terjauh"
        } else {
            "Kunci Acuan Titik Terdekat"
        }

        tvCalibGuide.text = if (isFar) {
            "Titik Terjauh (~5–10 m): arahkan ke objek bertekstur tegas sejauh 5–10 m, lalu tekan Kunci Acuan Titik Terjauh."
        } else {
            "Titik Dekat (~35–45 cm): arahkan ke objek berpola kontras sekitar 35–45 cm (panjang lengan bawah), tunggu fokus stabil, lalu tekan Kunci Acuan Titik Terdekat."
        }

        applyActiveCalibTabToSliders()
        updateCalibFocusIndicator()
    }

    private fun applyActiveCalibTabToSliders() {
        val cal = savedCalibration
        val curX = (if (isCalibFarTabActive) cal.farOffsetX else cal.nearOffsetX).coerceIn(-0.25f, 0.25f)
        val curY = (if (isCalibFarTabActive) cal.farOffsetY else cal.nearOffsetY).coerceIn(-0.25f, 0.25f)
        val curScale = (if (isCalibFarTabActive) cal.farScale else cal.nearScale).coerceIn(1.45f, 1.95f)

        seekOffsetX.progress = ((curX / 0.001f) + 250f).roundToInt().coerceIn(0, 500)
        seekOffsetY.progress = ((curY / 0.001f) + 250f).roundToInt().coerceIn(0, 500)
        seekFovScale.progress = ((curScale - 1.45f) / 0.001f).roundToInt().coerceIn(0, 500)

        renderer.updateCalibrationSliders(curX, curY, curScale)
        updateCalibSliderLabels(curX, curY, curScale)
    }

    private fun updateCalibSliderLabels(offsetX: Float, offsetY: Float, scale: Float) {
        val tag = if (isCalibFarTabActive) "Terjauh" else "Terdekat"
        val signX = if (offsetX >= 0f) "+" else ""
        val signY = if (offsetY >= 0f) "+" else ""
        tvOffsetXLabel.text = String.format(Locale.US, "Offset X (%s): %s%.3f", tag, signX, offsetX)
        tvOffsetYLabel.text = String.format(Locale.US, "Offset Y (%s): %s%.3f", tag, signY, offsetY)
        tvFovScaleLabel.text = String.format(Locale.US, "Skala FOV (%s): %.3f", tag, scale)
    }

    private fun updateCalibSavedSummary() {
        tvCalibSavedSummary.text = String.format(
            Locale.US,
            "Overlay 50/50 | Terjauh: %.2f D | Terdekat: %.2f D",
            savedCalibration.farDiopter,
            savedCalibration.nearDiopter
        )
    }

    private fun currentCalibrationDiopter(): Float {
        val diopter = if (renderer.hasFocusEstimate) {
            renderer.smoothedFocusDiopters
        } else {
            latestFocusDiopters
        }
        return diopter.coerceIn(0f, 10f)
    }

    private fun updateCalibFocusIndicator() {
        val state = renderer.focusRangeState(currentCalibrationDiopter())
        val rangePercent = (state.tFocus * 100f).roundToInt().coerceIn(0, 100)
        tvCalibFocus.text = String.format(
            Locale.US,
            "Fokus: %.2f D (Himpunan %.2f – %.2f D)\nPosisi Rentang: %d%%",
            state.clampedDiopter,
            state.farDiopter,
            state.effectiveNearDiopter,
            rangePercent
        )
    }

    private fun updateFocusStatusUi() {
        if (!::renderer.isInitialized || !::tvFocusStatus.isInitialized) return
        val recording = ::videoRecorder.isInitialized && videoRecorder.isRecording
        if (isCalibrationMode || recording || !hasCameraPermission()) {
            tvFocusStatus.visibility = View.GONE
            return
        }

        val state = renderer.focusRangeState(currentCalibrationDiopter())
        val rangePercent = (state.tFocus * 100f).roundToInt().coerceIn(0, 100)
        tvFocusStatus.text = String.format(
            Locale.US,
            "Fokus: %.2f D (%d%%)",
            state.smoothedDiopter,
            rangePercent
        )
        tvFocusStatus.visibility = View.VISIBLE
    }

    /**
     * Restore the last-used UI/debug configuration. Code-default field values are
     * used only when a key has never been written (first run). Nothing is forced.
     */
    private fun loadUiSettingsFromPrefs() {
        val prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE)

        isEisEnabled = prefs.getBoolean(KEY_EIS_ENABLED, isEisEnabled)
        selectedRollSignFlip = prefs.getBoolean(KEY_ROLL_SIGN_FLIP, selectedRollSignFlip)
        prefs.getString(KEY_ROLL_TEST_MODE, null)?.let { name ->
            selectedRollTestMode = runCatching {
                SmoothGlRenderer.RollTestMode.valueOf(name)
            }.getOrDefault(selectedRollTestMode)
        }
        isEisAutoMode = prefs.getBoolean(KEY_EIS_MODE, isEisAutoMode)
        isRsV2Enabled = prefs.getBoolean(KEY_RS_V2, isRsV2Enabled)

        // One-time migration from the removed Base fc + old per-lens yaw/pitch values.
        // Roll had no legacy slider, so both roll cutoffs start at 2.00 Hz.
        if (!prefs.getBoolean(KEY_FC_MIGRATED_V1, false)) {
            val hasLegacyBase = prefs.contains(LEGACY_KEY_BASE_FC)
            val hasLegacyYawPitch = prefs.contains(KEY_FC_WIDE_YAW) &&
                prefs.contains(KEY_FC_WIDE_PITCH) &&
                prefs.contains(KEY_FC_ULTRA_YAW) &&
                prefs.contains(KEY_FC_ULTRA_PITCH)
            if (hasLegacyBase && hasLegacyYawPitch) {
                val oldBaseFc = prefs.getFloat(LEGACY_KEY_BASE_FC, 0.30f)
                val scale = oldBaseFc / 0.30f
                fcWideYaw = (prefs.getFloat(KEY_FC_WIDE_YAW, fcWideYaw) * scale)
                    .coerceIn(0.1f, 2.5f)
                fcWidePitch = (prefs.getFloat(KEY_FC_WIDE_PITCH, fcWidePitch) * scale)
                    .coerceIn(0.1f, 2.5f)
                fcUltraYaw = (prefs.getFloat(KEY_FC_ULTRA_YAW, fcUltraYaw) * scale)
                    .coerceIn(0.1f, 2.5f)
                fcUltraPitch = (prefs.getFloat(KEY_FC_ULTRA_PITCH, fcUltraPitch) * scale)
                    .coerceIn(0.1f, 2.5f)
            }
            fcWideRoll = ROLL_FC_DEFAULT_HZ
            fcUltraRoll = ROLL_FC_DEFAULT_HZ
            prefs.edit()
                .putFloat(KEY_FC_WIDE_YAW, fcWideYaw)
                .putFloat(KEY_FC_WIDE_PITCH, fcWidePitch)
                .putFloat(KEY_FC_WIDE_ROLL, fcWideRoll)
                .putFloat(KEY_FC_ULTRA_YAW, fcUltraYaw)
                .putFloat(KEY_FC_ULTRA_PITCH, fcUltraPitch)
                .putFloat(KEY_FC_ULTRA_ROLL, fcUltraRoll)
                .putBoolean(KEY_FC_MIGRATED_V1, true)
                .remove(LEGACY_KEY_BASE_FC)
                .apply()
        } else {
            fcWideYaw = prefs.getFloat(KEY_FC_WIDE_YAW, fcWideYaw).coerceIn(0.1f, 2.5f)
            fcWidePitch = prefs.getFloat(KEY_FC_WIDE_PITCH, fcWidePitch).coerceIn(0.1f, 2.5f)
            fcWideRoll = prefs.getFloat(KEY_FC_WIDE_ROLL, fcWideRoll).coerceIn(0.1f, 2.5f)
            fcUltraYaw = prefs.getFloat(KEY_FC_ULTRA_YAW, fcUltraYaw).coerceIn(0.1f, 2.5f)
            fcUltraPitch = prefs.getFloat(KEY_FC_ULTRA_PITCH, fcUltraPitch).coerceIn(0.1f, 2.5f)
            fcUltraRoll = prefs.getFloat(KEY_FC_ULTRA_ROLL, fcUltraRoll).coerceIn(0.1f, 2.5f)
        }
        val defaultWideRs = if (isRsV2Enabled) {
            SmoothGlRenderer.WIDE_RS_FACTOR_DEFAULT
        } else {
            SmoothGlRenderer.LEGACY_WIDE_RS_FACTOR_DEFAULT
        }
        val defaultUltraRs = if (isRsV2Enabled) {
            SmoothGlRenderer.ULTRA_RS_FACTOR_DEFAULT
        } else {
            SmoothGlRenderer.LEGACY_ULTRA_RS_FACTOR_DEFAULT
        }
        wideRsFactor = prefs.getFloat(KEY_WIDE_RS_FACTOR, defaultWideRs)
            .coerceIn(SmoothGlRenderer.RS_FACTOR_MIN, SmoothGlRenderer.RS_FACTOR_MAX)
        ultraRsFactor = prefs.getFloat(KEY_ULTRA_RS_FACTOR, defaultUltraRs)
            .coerceIn(SmoothGlRenderer.RS_FACTOR_MIN, SmoothGlRenderer.RS_FACTOR_MAX)

        // Photo Pro settings
        activeProTab = prefs.getString(KEY_PHOTO_PRO_TAB, null)?.let { ProParamTab.valueOf(it) } ?: ProParamTab.FOCUS
        manualFocusIndex = prefs.getInt(KEY_PHOTO_PRO_FOCUS_IDX, 0)
        manualShutterIndex = prefs.getInt(KEY_PHOTO_PRO_SHUTTER_IDX, 0)
        manualIsoIndex = prefs.getInt(KEY_PHOTO_PRO_ISO_IDX, 0)
        manualWbIndex = prefs.getInt(KEY_PHOTO_PRO_WB_IDX, 0)

        // Video Pro settings
        activeVideoProTab = prefs.getString(KEY_VIDEO_PRO_TAB, null)?.let { ProParamTab.valueOf(it) } ?: ProParamTab.FOCUS
        videoManualFocusIndex = prefs.getInt(KEY_VIDEO_PRO_FOCUS_IDX, 0)
        videoManualShutterIndex = prefs.getInt(KEY_VIDEO_PRO_SHUTTER_IDX, 0)
        videoManualIsoIndex = prefs.getInt(KEY_VIDEO_PRO_ISO_IDX, 0)
        videoManualWbIndex = prefs.getInt(KEY_VIDEO_PRO_WB_IDX, 0)

        isPowerSaveModeEnabled = prefs.getBoolean(KEY_POWER_SAVE, isPowerSaveModeEnabled)

        isActionModeEnabled = prefs.getBoolean(KEY_ACTION_MODE_ENABLED, isActionModeEnabled)
        savedZoomBeforeActionMode = prefs.getFloat(KEY_SAVED_ZOOM_BEFORE_ACTION, 1.0f)
            .coerceIn(SmoothGlRenderer.MIN_ZOOM, SmoothGlRenderer.MAX_VIDEO_ZOOM)

        val defaultEasing = CubicBezierEasing.DEFAULT
        zoomEasing = CubicBezierEasing(
            prefs.getFloat(KEY_ZOOM_EASING_X1, defaultEasing.x1),
            prefs.getFloat(KEY_ZOOM_EASING_Y1, defaultEasing.y1),
            prefs.getFloat(KEY_ZOOM_EASING_X2, defaultEasing.x2),
            prefs.getFloat(KEY_ZOOM_EASING_Y2, defaultEasing.y2)
        )
        val savedZoomDurationMs = prefs.getInt(
            KEY_ZOOM_ANIM_DURATION_MS,
            ZOOM_ANIM_DURATION_DEFAULT_MS
        )
        val clampedZoomDurationMs = ((savedZoomDurationMs.coerceIn(
            ZOOM_ANIM_DURATION_MIN_MS,
            ZOOM_ANIM_DURATION_MAX_MS
        ) + ZOOM_ANIM_DURATION_STEP_MS / 2) / ZOOM_ANIM_DURATION_STEP_MS) *
            ZOOM_ANIM_DURATION_STEP_MS
        zoomAnimDurationMs = clampedZoomDurationMs
        if (::seekZoomDuration.isInitialized) {
            seekZoomDuration.progress =
                (clampedZoomDurationMs - ZOOM_ANIM_DURATION_MIN_MS) / ZOOM_ANIM_DURATION_STEP_MS
        }

        selectedFps = prefs.getInt(KEY_FPS, selectedFps)
        val stored1080 = prefs.getBoolean(
            KEY_STREAM_1080,
            selectedStreamSize == Camera2Controller.SIZE_1080P
        )
        selectedStreamSize = if (stored1080) {
            Camera2Controller.SIZE_1080P
        } else {
            Camera2Controller.SIZE_720P
        }
    }

    /** Persist every user-changeable UI/debug setting immediately. */
    private fun saveUiSettings() {
        getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE).edit()
            .putBoolean(KEY_EIS_ENABLED, isEisEnabled)
            .putBoolean(KEY_ROLL_SIGN_FLIP, selectedRollSignFlip)
            .putString(KEY_ROLL_TEST_MODE, selectedRollTestMode.name)
            .putBoolean(KEY_EIS_MODE, isEisAutoMode)
            .putBoolean(KEY_RS_V2, isRsV2Enabled)
            .putFloat(KEY_FC_WIDE_YAW, fcWideYaw)
            .putFloat(KEY_FC_WIDE_PITCH, fcWidePitch)
            .putFloat(KEY_FC_WIDE_ROLL, fcWideRoll)
            .putFloat(KEY_FC_ULTRA_YAW, fcUltraYaw)
            .putFloat(KEY_FC_ULTRA_PITCH, fcUltraPitch)
            .putFloat(KEY_FC_ULTRA_ROLL, fcUltraRoll)
            .putFloat(KEY_WIDE_RS_FACTOR, wideRsFactor)
            .putFloat(KEY_ULTRA_RS_FACTOR, ultraRsFactor)
            .putBoolean(KEY_POWER_SAVE, isPowerSaveModeEnabled)
            .putInt(KEY_FPS, selectedFps)
            .putBoolean(KEY_STREAM_1080, selectedStreamSize == Camera2Controller.SIZE_1080P)
            .putInt(KEY_ZOOM_ANIM_DURATION_MS, zoomAnimDurationMs)
            // Action Mode settings
            .putBoolean(KEY_ACTION_MODE_ENABLED, isActionModeEnabled)
            .putFloat(KEY_SAVED_ZOOM_BEFORE_ACTION, savedZoomBeforeActionMode)
            // Photo Pro settings
            .putString(KEY_PHOTO_PRO_TAB, activeProTab.name)
            .putInt(KEY_PHOTO_PRO_FOCUS_IDX, manualFocusIndex)
            .putInt(KEY_PHOTO_PRO_SHUTTER_IDX, manualShutterIndex)
            .putInt(KEY_PHOTO_PRO_ISO_IDX, manualIsoIndex)
            .putInt(KEY_PHOTO_PRO_WB_IDX, manualWbIndex)
            // Video Pro settings
            .putString(KEY_VIDEO_PRO_TAB, activeVideoProTab.name)
            .putInt(KEY_VIDEO_PRO_FOCUS_IDX, videoManualFocusIndex)
            .putInt(KEY_VIDEO_PRO_SHUTTER_IDX, videoManualShutterIndex)
            .putInt(KEY_VIDEO_PRO_ISO_IDX, videoManualIsoIndex)
            .putInt(KEY_VIDEO_PRO_WB_IDX, videoManualWbIndex)
            .apply()
    }

    private fun saveZoomEasingToPrefs(easing: CubicBezierEasing) {
        getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE).edit()
            .putFloat(KEY_ZOOM_EASING_X1, easing.x1)
            .putFloat(KEY_ZOOM_EASING_Y1, easing.y1)
            .putFloat(KEY_ZOOM_EASING_X2, easing.x2)
            .putFloat(KEY_ZOOM_EASING_Y2, easing.y2)
            .apply()
    }

    private fun applyZoomAnimDuration(durationMs: Int, persist: Boolean) {
        val effectiveMs = durationMs.coerceIn(
            ZOOM_ANIM_DURATION_MIN_MS,
            ZOOM_ANIM_DURATION_MAX_MS
        )
        zoomAnimDurationMs = effectiveMs
        if (::tvZoomDurationValue.isInitialized) {
            tvZoomDurationValue.text = "$effectiveMs ms"
        }
        if (::renderer.isInitialized) {
            renderer.setPresetZoomDurationSec(effectiveMs / 1000f)
        }
        if (::cameraController.isInitialized) {
            cameraController.setPresetAnimationDurationMs(effectiveMs.toLong())
        }
        if (persist) {
            getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE).edit()
                .putInt(KEY_ZOOM_ANIM_DURATION_MS, effectiveMs)
                .apply()
        }
    }

    private fun loadCalibrationFromPrefs(): ParallaxCalibration {
        val prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE)
        val def = ParallaxCalibration()
        val loaded = ParallaxCalibration(
            farDiopter = prefs.getFloat(KEY_FAR_DIOPTER, def.farDiopter),
            farOffsetX = prefs.getFloat(KEY_FAR_OFFSET_X, def.farOffsetX),
            farOffsetY = prefs.getFloat(KEY_FAR_OFFSET_Y, def.farOffsetY),
            farScale = prefs.getFloat(KEY_FAR_SCALE, def.farScale),
            nearDiopter = prefs.getFloat(KEY_NEAR_DIOPTER, def.nearDiopter),
            nearOffsetX = prefs.getFloat(KEY_NEAR_OFFSET_X, def.nearOffsetX),
            nearOffsetY = prefs.getFloat(KEY_NEAR_OFFSET_Y, def.nearOffsetY),
            nearScale = prefs.getFloat(KEY_NEAR_SCALE, def.nearScale)
        )
        // Rentang near <= far tetap dipertahankan: renderer memakai effectiveNear = far + 0.20 D.
        return loaded
    }

    private fun saveCalibrationToPrefs(cal: ParallaxCalibration) {
        getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE).edit()
            .putFloat(KEY_FAR_DIOPTER, cal.farDiopter)
            .putFloat(KEY_FAR_OFFSET_X, cal.farOffsetX)
            .putFloat(KEY_FAR_OFFSET_Y, cal.farOffsetY)
            .putFloat(KEY_FAR_SCALE, cal.farScale)
            .putFloat(KEY_NEAR_DIOPTER, cal.nearDiopter)
            .putFloat(KEY_NEAR_OFFSET_X, cal.nearOffsetX)
            .putFloat(KEY_NEAR_OFFSET_Y, cal.nearOffsetY)
            .putFloat(KEY_NEAR_SCALE, cal.nearScale)
            .apply()
    }

    private fun setupRecordingControl() {
        btnRecordContainer.setOnClickListener {
            if (isPhotoMode) {
                capturePhoto()
            } else if (videoRecorder.isRecording) {
                stopVideoRecording()
            } else {
                startVideoRecording()
            }
        }
    }

    private fun startLogRecording() {
        if (isLogRecording || isLogSaving || videoRecorder.isRecording) return
        isLogRecording = true
        logRecordStartTimeMs = SystemClock.elapsedRealtime()
        
        // Update UI
        btnLogRecord.text = "LOG: 10s"
        btnLogRecord.setTextColor(Color.parseColor("#FFFF0000"))
        
        // Start countdown
        mainHandler.post(logRecordCountdownRunnable)
        
        // Tell renderer to start logging
        renderer.startLogRecording()
        cameraController.setCaptureTimingEnabled(true)
        
        Toast.makeText(this, "Debug log recording started (10s)", Toast.LENGTH_SHORT).show()
    }

    private fun stopLogRecording() {
        if (!isLogRecording) return
        isLogRecording = false
        mainHandler.removeCallbacks(logRecordCountdownRunnable)
        
        // Tell renderer to stop logging and get data
        val (gyroEntries, frameEntries) = renderer.stopLogRecording()
        isLogSaving = true
        
        // Write files in background
        Thread({
            val savedPath = writeLogFiles(gyroEntries, frameEntries)
            runOnUiThread {
                isLogSaving = false
                btnLogRecord.text = "LOG"
                btnLogRecord.setTextColor(Color.parseColor("#FF00FF00"))
                if (savedPath != null) {
                    Toast.makeText(this, "Log saved to $savedPath", Toast.LENGTH_LONG).show()
                } else {
                    Toast.makeText(this, "Failed to save log", Toast.LENGTH_SHORT).show()
                }
            }
        }, "LogFileWriter").start()
    }

    // Action Mode Post-Stabilization
    private fun startActionModePostStabilization(rawVideoPath: String) {
        isActionModePostStabilizing = true
        actionModeRawVideoPath = rawVideoPath
        
        runOnUiThread {
            layoutPostStabilizeOverlay.visibility = View.VISIBLE
            tvPostStabilizeStatus.text = "Menganalisis data gerak..."
            postStabilizeProgressBar.progress = 5
        }
        
        // Get recorded data from renderer
        val recordingData = renderer.stopActionModeRecording()
        if (recordingData == null) {
            runOnUiThread {
                finishActionModePostStabilization(success = false, error = "Gagal mendapatkan data recording")
            }
            return
        }
        
        val (rawPath, dataPair) = recordingData
        val (frameTimestamps, gyroSamples) = dataPair
        
        Thread({
            try {
                // Phase 1: Initialize post-stabilizer
                runOnUiThread {
                    tvPostStabilizeStatus.text = "Menyiapkan stabilisasi..."
                    postStabilizeProgressBar.progress = 15
                }
                
                val stabilizer = ActionPostStabilizer(this)
                
                runOnUiThread {
                    tvPostStabilizeStatus.text = "Memproses stabilisasi zero-phase..."
                    postStabilizeProgressBar.progress = 30
                }
                
                // Phase 2: Run post-stabilization (this does the heavy lifting)
                val outputPath = stabilizer.stabilize(
                    rawVideoPath = rawPath,
                    frameTimestampsNs = frameTimestamps,
                    gyroSamples = gyroSamples,
                    cropScale = SmoothGlRenderer.ACTION_MODE_CROP_SCALE,
                    rollSignFlip = renderer.eisRollSignValue == "flipped",
                    progressCallback = object : ActionPostStabilizer.ProgressCallback {
                        override fun onProgress(progress: Float, status: String) {
                            runOnUiThread {
                                postStabilizeProgressBar.progress = 30 + (progress * 0.6f).toInt()
                                tvPostStabilizeStatus.text = status
                            }
                        }
                    }
                )
                
                runOnUiThread {
                    tvPostStabilizeStatus.text = "Menyimpan ke galeri..."
                    postStabilizeProgressBar.progress = 95
                }
                
                // Phase 3: Copy audio from original and save to MediaStore
                if (outputPath != null) {
                    val finalPath = copyAudioAndSaveToMediaStore(rawPath, outputPath)
                    runOnUiThread {
                        finishActionModePostStabilization(success = true, finalPath = finalPath)
                    }
                } else {
                    runOnUiThread {
                        finishActionModePostStabilization(success = false, error = "Stabilisasi gagal")
                    }
                }
                
            } catch (e: Exception) {
                Log.e("ActionMode", "Post-stabilization failed", e)
                runOnUiThread {
                    finishActionModePostStabilization(success = false, error = "Error: ${e.message}")
                }
            }
        }, "ActionModePostStabilizer").start()
    }
    
    private fun finishActionModePostStabilization(
        success: Boolean,
        finalPath: String? = null,
        error: String? = null
    ) {
        // Capture fallback path BEFORE nulling it
        val fallbackRawPath = actionModeRawVideoPath
        isActionModePostStabilizing = false
        actionModeRawVideoPath = null
        
        layoutPostStabilizeOverlay.visibility = View.GONE
        postStabilizeProgressBar.progress = 0
        
        if (success) {
            Toast.makeText(this, "Video Action Mode disimpan: $finalPath", Toast.LENGTH_LONG).show()
        } else {
            Toast.makeText(this, "Stabilisasi gagal: ${error ?: "Unknown error"}", Toast.LENGTH_LONG).show()
            // Fallback: save raw video to MediaStore using captured path
            fallbackRawPath?.let { rawPath ->
                Thread({
                    saveRawVideoToMediaStore(rawPath)
                }, "SaveRawFallback").start()
            }
        }
    }
    
    private fun copyAudioAndSaveToMediaStore(rawVideoPath: String, stabilizedVideoPath: String): String {
        // Copy audio from raw video to stabilized video and save to MediaStore
        // For now, return the stabilized video path - the MediaStore insert happens in ActionPostStabilizer
        return stabilizedVideoPath
    }
    
    private fun saveRawVideoToMediaStore(rawPath: String) {
        val file = File(rawPath)
        if (!file.exists() || file.length() == 0L) {
            Log.e("ActionMode", "Raw video file not found or empty: $rawPath")
            return
        }
        
        val timestamp = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
        val fileName = "VID_ACTION_$timestamp.mp4"
        
        val resolver = contentResolver
        val values = ContentValues().apply {
            put(MediaStore.Video.Media.DISPLAY_NAME, fileName)
            put(MediaStore.Video.Media.MIME_TYPE, "video/mp4")
            put(MediaStore.Video.Media.RELATIVE_PATH, Environment.DIRECTORY_DCIM + "/Camera")
            put(MediaStore.Video.Media.IS_PENDING, 1)
        }
        
        val uri = resolver.insert(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, values)
            ?: run { Log.e("ActionMode", "Failed to insert MediaStore record"); return }
        
        val pfd = resolver.openFileDescriptor(uri, "rw")
            ?: run { Log.e("ActionMode", "Failed to open FileDescriptor for $uri"); return }
        
        try {
            file.inputStream().copyTo(FileOutputStream(pfd.fileDescriptor))
            Log.i("ActionMode", "Raw video copied to MediaStore temp file")
        } catch (e: Exception) {
            Log.e("ActionMode", "Failed to copy raw video to MediaStore", e)
        } finally {
            try { pfd.close() } catch (_: Exception) {}
        }
        
        // Mark as ready
        val pendingValues = ContentValues().apply {
            put(MediaStore.Video.Media.IS_PENDING, 0)
        }
        resolver.update(uri, pendingValues, null, null)
        
        // Scan for gallery
        MediaScannerConnection.scanFile(this, arrayOf(file.absolutePath), arrayOf("video/mp4"), null)
        
        Log.i("ActionMode", "Raw video saved to MediaStore: $uri")
    }

    data class MetaData(
        val deviceModel: String,
        val cameraId: String,
        val resolution: String,
        val fps: Int,
        val eisEnabled: Boolean,
        val debugRollMode: String,
        val sensorTimestampSource: String,
        val displayRotation: Int,
        val viewWidth: Int,
        val viewHeight: Int,
        val halfFovX: Float,
        val halfFovY: Float,
        val cropScale: Float,
        val highPassTauSec: Float,
        val gyroRingSize: Int,
        val gyroLookupOffsetNs: Long,
        val gyroSamplingPeriodUs: Int,
        val gyroMaxReportLatencyUs: Int
    )

    private fun writeLogFiles(gyroEntries: List<SmoothGlRenderer.GyroLogEntry>, frameEntries: List<SmoothGlRenderer.FrameLogEntry>): String? {
        val timestamp = SimpleDateFormat("yyyyMMdd_HHmmss_SSS", Locale.US).format(Date())
        val folderName = "smoothlog_$timestamp"

        // Let CaptureResults that correspond to the final logged frames arrive.
        try {
            Thread.sleep(80L)
        } catch (_: InterruptedException) {
            Thread.currentThread().interrupt()
        }
        val timingReport = renderer.finalizeCaptureTiming()
        cameraController.setCaptureTimingEnabled(false)

        // Build meta.txt
        val metaBuilder = StringBuilder()
        metaBuilder.append("device_model=${Build.MANUFACTURER} ${Build.MODEL}\n")
        val activeIsUltra = !renderer.isCommittedWide
        metaBuilder.append("camera_id=${cameraController.wideCameraId}\n")
        metaBuilder.append("active_lens=${if (activeIsUltra) "ultra" else "wide"}\n")
        val activeCameraId = if (activeIsUltra) {
            cameraController.ultrawideCameraId ?: cameraController.wideCameraId
        } else {
            cameraController.wideCameraId
        }
        metaBuilder.append("active_camera_id=$activeCameraId\n")
        metaBuilder.append("resolution=${selectedStreamSize.width}x${selectedStreamSize.height}\n")
        metaBuilder.append("fps=${selectedFps}\n")
        metaBuilder.append("eis_enabled=${isEisEnabled}\n")
        metaBuilder.append("eis_mode=${if (isEisAutoMode) "auto" else "manual"}\n")
        metaBuilder.append("debug_roll_mode=${renderer.eisRollTestModeValue}\n")
        metaBuilder.append("sensor_timestamp_source=BOOTTIME\n")
        metaBuilder.append("display_rotation=${renderer.displayRotationDeg}\n")
        metaBuilder.append("view_width=${renderer.viewWidthPx}\n")
        metaBuilder.append("view_height=${renderer.viewHeightPx}\n")
        metaBuilder.append("half_fov_x_rad=${if (renderer.isCommittedWide) renderer.wideHalfFovX else renderer.ultraHalfFovX}\n")
        metaBuilder.append("half_fov_y_rad=${if (renderer.isCommittedWide) renderer.wideHalfFovY else renderer.ultraHalfFovY}\n")
        metaBuilder.append("crop_scale=${if (renderer.isCommittedWide) SmoothGlRenderer.EIS_CROP_SCALE_WIDE else if (renderer.isActionModeActive) renderer.actionCropScaleValue else SmoothGlRenderer.EIS_CROP_SCALE_ULTRA}\n")
        metaBuilder.append("high_pass_tau_sec=${SmoothGlRenderer.EIS_TAU_SEC}\n")
        metaBuilder.append("limiter_v2=1\n")
        metaBuilder.append("limiter_v21=1\n")
        metaBuilder.append("rs_v2=${renderer.rsV2Flag}\n")
        metaBuilder.append("dynamic_fc=0\n")
        metaBuilder.append("rs_budget=${renderer.eisRsBudgetValue}\n")
        metaBuilder.append("gyro_thread=${firstGyroThreadNameAfterResume ?: "none"}\n")
        if (gyroEntries.isNotEmpty()) {
            val delaysMs = gyroEntries
                .map { (it.callbackElapsedRealtimeNs - it.sensorTimestampNs) / 1_000_000.0 }
                .sorted()
            val mid = delaysMs.size / 2
            val medianDelayMs = if (delaysMs.size % 2 == 1) {
                delaysMs[mid]
            } else {
                (delaysMs[mid - 1] + delaysMs[mid]) * 0.5
            }
            val p95Index = ((delaysMs.size - 1) * 0.95).roundToInt().coerceIn(0, delaysMs.size - 1)
            val p95DelayMs = delaysMs[p95Index]
            metaBuilder.append(String.format(Locale.US, "gyro_callback_delay_median_ms=%.3f\n", medianDelayMs))
            metaBuilder.append(String.format(Locale.US, "gyro_callback_delay_p95_ms=%.3f\n", p95DelayMs))
        } else {
            metaBuilder.append("gyro_callback_delay_median_ms=unavailable\n")
            metaBuilder.append("gyro_callback_delay_p95_ms=unavailable\n")
        }
        metaBuilder.append("fps_boost=${if (cameraController.fpsBoostEnabled) 1 else 0}\n")
        metaBuilder.append("power_save_mode=${if (isPowerSaveModeEnabled) 1 else 0}\n")
        // Action Mode settings
        metaBuilder.append("action_mode=${if (isActionModeEnabled) "on" else "off"}\n")
        metaBuilder.append("action_crop_scale=${SmoothGlRenderer.ACTION_MODE_CROP_SCALE}\n")
        metaBuilder.append("wide_camera_disabled_by_action_mode=${if (isActionModeEnabled) "true" else "false"}\n")
        metaBuilder.append("fc_wide_yaw=${renderer.eisEffectiveFcWideYawValue}\n")
        metaBuilder.append("fc_wide_pitch=${renderer.eisEffectiveFcWidePitchValue}\n")
        metaBuilder.append("fc_ultra_yaw=${renderer.eisEffectiveFcUltraYawValue}\n")
        metaBuilder.append("fc_ultra_pitch=${renderer.eisEffectiveFcUltraPitchValue}\n")
        metaBuilder.append("wide_rs_factor=${renderer.eisWideRsFactorValue}\n")
        metaBuilder.append("ultra_rs_factor=${renderer.eisUltraRsFactorValue}\n")
        // Pro mode manual settings
        metaBuilder.append("photo_pro_tab=${activeProTab.name}\n")
        metaBuilder.append("photo_pro_focus_idx=${manualFocusIndex}\n")
        metaBuilder.append("photo_pro_shutter_idx=${manualShutterIndex}\n")
        metaBuilder.append("photo_pro_iso_idx=${manualIsoIndex}\n")
        metaBuilder.append("photo_pro_wb_idx=${manualWbIndex}\n")
        metaBuilder.append("video_pro_tab=${activeVideoProTab.name}\n")
        metaBuilder.append("video_pro_focus_idx=${videoManualFocusIndex}\n")
        metaBuilder.append("video_pro_shutter_idx=${videoManualShutterIndex}\n")
        metaBuilder.append("video_pro_iso_idx=${videoManualIsoIndex}\n")
        metaBuilder.append("video_pro_wb_idx=${videoManualWbIndex}\n")
        metaBuilder.append("gyro_ring_size=${SmoothGlRenderer.GYRO_RING_SIZE}\n")
        metaBuilder.append("gyro_lookup_offset_ns=${renderer.lastMidFrameOffsetNs}\n")
        metaBuilder.append("gyro_lookup_offset_mode=mid_frame_exposure\n")
        metaBuilder.append("gyro_lookup_offset_wide_ns=${renderer.lastMidFrameOffsetNsWide}\n")
        metaBuilder.append("gyro_lookup_offset_ultra_ns=${renderer.lastMidFrameOffsetNsUltra}\n")
        metaBuilder.append("gyro_debug_offset_ns=${renderer.gyroOffsetNsValue}\n")
        metaBuilder.append("eis_row_strips=${SmoothGlRenderer.EIS_ROW_STRIPS}\n")
        metaBuilder.append("gyro_sampling_period_us=5000\n")
        metaBuilder.append("gyro_max_report_latency_us=0\n")

        // Per-lens CameraCharacteristics / preview / FOV report.
        val wideReport = cameraController.getLensReport(Camera2Controller.Lens.WIDE)
        val ultraReport = cameraController.getLensReport(Camera2Controller.Lens.ULTRAWIDE)
        appendLensReport(metaBuilder, "wide", wideReport, renderer.eisRollSignValue)
        appendLensReport(metaBuilder, "ultra", ultraReport, renderer.eisRollSignValue)

        val equality = when {
            timingReport.frameCount <= 0 -> "unknown_no_logged_frames"
            timingReport.exactMatches == timingReport.frameCount -> "yes"
            timingReport.exactMatches == 0 -> "no"
            else -> "partial"
        }
        metaBuilder.append("roll_sign_state=${renderer.eisRollSignValue}\n")
        metaBuilder.append("capture_timing_results_logged=${timingReport.recordedResults}\n")
        metaBuilder.append("frame_capture_timing_exact_matches=${timingReport.exactMatches}\n")
        metaBuilder.append("frame_capture_timing_nearest_matches=${timingReport.nearestMatches}\n")
        metaBuilder.append("frame_capture_timing_attached_matches=${timingReport.exactMatches + timingReport.nearestMatches}\n")
        metaBuilder.append("frame_capture_timing_total_frames=${timingReport.frameCount}\n")
        metaBuilder.append("capture_timing_exact_match_ratio=${if (timingReport.frameCount > 0) timingReport.exactMatches.toFloat() / timingReport.frameCount else 0f}\n")
        metaBuilder.append("surface_texture_timestamp_equals_sensor_timestamp=$equality\n")
        metaBuilder.append("surface_texture_timestamp_equals_sensor_timestamp_detail=${timingReport.exactMatches}/${timingReport.frameCount}\n")

        // Build gyro.csv
        val gyroBuilder = StringBuilder()
        gyroBuilder.append("sensor_timestamp_ns,callback_elapsed_realtime_ns,raw_wx,raw_wy,raw_wz,remapped_wx,remapped_wy,remapped_wz\n")
        for (entry in gyroEntries) {
            gyroBuilder.append("${entry.sensorTimestampNs},${entry.callbackElapsedRealtimeNs},${entry.rawWx},${entry.rawWy},${entry.rawWz},${entry.remappedWx},${entry.remappedWy},${entry.remappedWz}\n")
        }
        
        // Build frame.csv (existing columns unchanged; Limiter v2 and v2.1/RS v2 columns appended at the end).
        val frameBuilder = StringBuilder()
        frameBuilder.append("frame_index,surface_texture_timestamp_ns,on_draw_frame_elapsed_realtime_ns,gyro_timestamp_used_ns,integrated_yaw,integrated_pitch,integrated_roll,high_pass_yaw,high_pass_pitch,high_pass_roll,shift_x_before_clamp,shift_y_before_clamp,shift_x_after_clamp,shift_y_after_clamp,roll_deg,eis_matrix,rolling_shutter_skew_ns,exposure_time_ns,frame_duration_ns,limiter_v2,out_yaw,out_pitch,out_roll,guard_scale_k,active_lens,limiter_v21,rs_v2,dynamic_fc,eis_status,gyro_age_ms,gyro_sample_count,effective_fc_yaw,effective_fc_pitch,effective_fc_roll,rs_k_pitch,rs_k_yaw,zoom,persp_center_err_ndc,persp_corner_extra_ndc\n")
        for (entry in frameEntries) {
            val matrixStr = entry.eisMatrix.joinToString(",")
            val activeLens = if (entry.isUltra) "ultra" else "wide"
            frameBuilder.append("${entry.frameIndex},${entry.surfaceTextureTimestampNs},${entry.onDrawFrameElapsedRealtimeNs},${entry.gyroTimestampUsedNs},${entry.integratedYaw},${entry.integratedPitch},${entry.integratedRoll},${entry.highPassYaw},${entry.highPassPitch},${entry.highPassRoll},${entry.shiftXBeforeClamp},${entry.shiftYBeforeClamp},${entry.shiftXAfterClamp},${entry.shiftYAfterClamp},${entry.rollDeg},$matrixStr,${entry.rollingShutterSkewNs},${entry.exposureTimeNs},${entry.frameDurationNs},${entry.limiterV2},${entry.outYaw},${entry.outPitch},${entry.outRoll},${entry.guardScaleK},$activeLens,${entry.limiterV21},${entry.rsV2},${entry.dynamicFc},${entry.eisStatus},${entry.gyroAgeMs},${entry.gyroSampleCount},${entry.effectiveFcYaw},${entry.effectiveFcPitch},${entry.effectiveFcRoll},${entry.rsKPitch},${entry.rsKYaw},${entry.zoom},${entry.perspCenterErrNdc},${entry.perspCornerExtraNdc}\n")
        }
        
        val metaContent = metaBuilder.toString()
        val gyroContent = gyroBuilder.toString()
        val frameContent = frameBuilder.toString()
        
        // Save using MediaStore (API 29+) or fallback
        return if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            saveUsingMediaStore(folderName, metaContent, gyroContent, frameContent)
        } else {
            saveUsingExternalFilesDir(folderName, metaContent, gyroContent, frameContent)
        }
    }

    private fun appendLensReport(
        builder: StringBuilder,
        prefix: String,
        report: Camera2Controller.LensReport,
        rollSign: String
    ) {
        builder.append("${prefix}_camera_id=${report.cameraId ?: "unavailable"}\n")
        builder.append("${prefix}_focal_lengths_mm=${report.focalLengthsMm?.joinToString(",") ?: "unavailable"}\n")
        builder.append("${prefix}_focal_length_used_mm=${report.focalLengthUsedMm?.let { fmtFloat(it) } ?: "unavailable"}\n")
        builder.append("${prefix}_sensor_physical_size_mm=${report.physicalSizeMm?.let { "${fmtFloat(it.width)}x${fmtFloat(it.height)}" } ?: "unavailable"}\n")
        builder.append("${prefix}_sensor_active_array=${report.activeArray?.let { "${it.left},${it.top},${it.right},${it.bottom} (${it.width()}x${it.height()})" } ?: "unavailable"}\n")
        builder.append("${prefix}_sensor_orientation=${report.sensorOrientation ?: "unavailable"}\n")
        builder.append("${prefix}_sensor_timestamp_source=${sensorTimestampSourceLabel(report.sensorTimestampSource)}\n")
        builder.append("${prefix}_sensor_rolling_shutter_skew_in_result_keys=${boolLabel(report.rollingShutterSkewInResultKeys)}\n")
        builder.append("${prefix}_sensor_exposure_time_in_result_keys=${boolLabel(report.exposureTimeInResultKeys)}\n")
        builder.append("${prefix}_sensor_frame_duration_in_result_keys=${boolLabel(report.frameDurationInResultKeys)}\n")
        builder.append("${prefix}_preview_stream_size=${report.previewStreamSize?.let { "${it.width}x${it.height}" } ?: "unavailable"}\n")
        builder.append("${prefix}_preview_fps_range=${report.previewFpsRange?.let { "${it.lower}-${it.upper}" } ?: "unavailable"}\n")
        builder.append("${prefix}_preview_crop_rect=${report.previewCropRect?.let { "${it.left},${it.top},${it.right},${it.bottom} (${it.width()}x${it.height()})" } ?: "unavailable"}\n")
        builder.append("${prefix}_half_fov_portrait_x_rad=${report.halfFovPortraitXRad?.let { fmtFloat(it) } ?: "unavailable"}\n")
        builder.append("${prefix}_half_fov_portrait_x_deg=${report.halfFovPortraitXRad?.let { fmtFloat(Math.toDegrees(it.toDouble()).toFloat()) } ?: "unavailable"}\n")
        builder.append("${prefix}_half_fov_portrait_y_rad=${report.halfFovPortraitYRad?.let { fmtFloat(it) } ?: "unavailable"}\n")
        builder.append("${prefix}_half_fov_portrait_y_deg=${report.halfFovPortraitYRad?.let { fmtFloat(Math.toDegrees(it.toDouble()).toFloat()) } ?: "unavailable"}\n")

        val codeX = if (report.lens == Camera2Controller.Lens.WIDE) {
            SmoothGlRenderer.WIDE_HALF_FOV_SHORT_RAD
        } else {
            SmoothGlRenderer.ULTRA_HALF_FOV_SHORT_RAD
        }
        val codeY = if (report.lens == Camera2Controller.Lens.WIDE) {
            SmoothGlRenderer.WIDE_HALF_FOV_LONG_RAD
        } else {
            SmoothGlRenderer.ULTRA_HALF_FOV_LONG_RAD
        }
        builder.append("${prefix}_half_fov_portrait_x_code_rad=${fmtFloat(codeX)}\n")
        builder.append("${prefix}_half_fov_portrait_y_code_rad=${fmtFloat(codeY)}\n")
        builder.append("${prefix}_half_fov_portrait_x_delta_rad=${report.halfFovPortraitXRad?.let { fmtFloat(it.toFloat() - codeX) } ?: "unavailable"}\n")
        builder.append("${prefix}_half_fov_portrait_y_delta_rad=${report.halfFovPortraitYRad?.let { fmtFloat(it.toFloat() - codeY) } ?: "unavailable"}\n")

        builder.append("${prefix}_control_video_stabilization_mode=${stabilizationModeLabel(report.controlVideoStabilizationMode, video = true)}\n")
        builder.append("${prefix}_lens_optical_stabilization_mode=${stabilizationModeLabel(report.lensOpticalStabilizationMode, video = false)}\n")
        builder.append("${prefix}_control_video_stabilization_available=${report.controlVideoStabilizationAvailable?.joinToString(",") ?: "unavailable"}\n")
        builder.append("${prefix}_optical_stabilization_supported=${boolLabel(report.hasOpticalStabilization)}\n")
        builder.append("${prefix}_optical_stabilization_available=${report.lensOpticalStabilizationAvailable?.joinToString(",") ?: "unavailable"}\n")
        builder.append("${prefix}_roll_sign=$rollSign\n")
    }

    private fun fmtFloat(value: Float): String =
        String.format(Locale.US, "%.6f", value)

    private fun boolLabel(value: Boolean?): String = when (value) {
        true -> "true"
        false -> "false"
        null -> "unavailable"
    }

    private fun sensorTimestampSourceLabel(value: Int?): String = when (value) {
        1 -> "REALTIME (BOOTTIME)"
        0 -> "UNKNOWN"
        null -> "unavailable"
        else -> "unavailable (raw=$value)"
    }

    private fun stabilizationModeLabel(value: Int?, video: Boolean): String {
        if (value == null) return "unavailable"
        return if (video) {
            when (value) {
                0 -> "OFF(0)"
                1 -> "ON(1)"
                2 -> "PREVIEW_STABILIZATION(2)"
                else -> "raw($value)"
            }
        } else {
            when (value) {
                0 -> "OFF(0)"
                1 -> "ON(1)"
                else -> "raw($value)"
            }
        }
    }

    private fun saveUsingMediaStore(folderName: String, metaContent: String, gyroContent: String, frameContent: String): String? {
        val resolver = contentResolver
        val folderValues = ContentValues().apply {
            put(MediaStore.Files.FileColumns.DISPLAY_NAME, folderName)
            put(MediaStore.Files.FileColumns.MIME_TYPE, "text/plain")
            put(MediaStore.Files.FileColumns.RELATIVE_PATH, "Documents/smoothlog/")
            put(MediaStore.Files.FileColumns.IS_PENDING, 1)
        }
        val folderUri = resolver.insert(MediaStore.Files.getContentUri("external"), folderValues) ?: return null
        
        try {
            // Write meta.txt
            val metaValues = ContentValues().apply {
                put(MediaStore.Files.FileColumns.DISPLAY_NAME, "meta.txt")
                put(MediaStore.Files.FileColumns.MIME_TYPE, "text/plain")
                put(MediaStore.Files.FileColumns.RELATIVE_PATH, "Documents/smoothlog/$folderName/")
                put(MediaStore.Files.FileColumns.IS_PENDING, 1)
            }
            val metaUri = resolver.insert(MediaStore.Files.getContentUri("external"), metaValues) ?: return null
            resolver.openOutputStream(metaUri)?.use { it.write(metaContent.toByteArray()) }
            val metaUpdateValues = ContentValues().apply { put(MediaStore.Files.FileColumns.IS_PENDING, 0) }
            resolver.update(metaUri, metaUpdateValues, null, null)
            
            // Write gyro.csv
            val gyroValues = ContentValues().apply {
                put(MediaStore.Files.FileColumns.DISPLAY_NAME, "gyro.csv")
                put(MediaStore.Files.FileColumns.MIME_TYPE, "text/csv")
                put(MediaStore.Files.FileColumns.RELATIVE_PATH, "Documents/smoothlog/$folderName/")
                put(MediaStore.Files.FileColumns.IS_PENDING, 1)
            }
            val gyroUri = resolver.insert(MediaStore.Files.getContentUri("external"), gyroValues) ?: return null
            resolver.openOutputStream(gyroUri)?.use { it.write(gyroContent.toByteArray()) }
            val gyroUpdateValues = ContentValues().apply { put(MediaStore.Files.FileColumns.IS_PENDING, 0) }
            resolver.update(gyroUri, gyroUpdateValues, null, null)
            
            // Write frame.csv
            val frameValues = ContentValues().apply {
                put(MediaStore.Files.FileColumns.DISPLAY_NAME, "frame.csv")
                put(MediaStore.Files.FileColumns.MIME_TYPE, "text/csv")
                put(MediaStore.Files.FileColumns.RELATIVE_PATH, "Documents/smoothlog/$folderName/")
                put(MediaStore.Files.FileColumns.IS_PENDING, 1)
            }
            val frameUri = resolver.insert(MediaStore.Files.getContentUri("external"), frameValues) ?: return null
            resolver.openOutputStream(frameUri)?.use { it.write(frameContent.toByteArray()) }
            val frameUpdateValues = ContentValues().apply { put(MediaStore.Files.FileColumns.IS_PENDING, 0) }
            resolver.update(frameUri, frameUpdateValues, null, null)
            
            // Mark folder as complete
            val folderUpdateValues = ContentValues().apply { put(MediaStore.Files.FileColumns.IS_PENDING, 0) }
            resolver.update(folderUri, folderUpdateValues, null, null)
            
            return "Documents/smoothlog/$folderName"
        } catch (e: Exception) {
            return null
        }
    }

    private fun saveUsingExternalFilesDir(folderName: String, metaContent: String, gyroContent: String, frameContent: String): String? {
        val dir = File(getExternalFilesDir(Environment.DIRECTORY_DOCUMENTS), "smoothlog/$folderName").apply { mkdirs() }
        if (!dir.exists()) return null
        
        try {
            File(dir, "meta.txt").writeText(metaContent)
            File(dir, "gyro.csv").writeText(gyroContent)
            File(dir, "frame.csv").writeText(frameContent)
            return dir.absolutePath
        } catch (e: Exception) {
            return null
        }
    }

    private fun capturePhoto() {
        if (isCalibrationMode || isCapturingPhoto) return
        isCapturingPhoto = true
        triggerShutterFlashAnimation()

        val captureZoom = displayedZoom
        val captureFocusDiopters = currentCalibrationDiopter()
        val captureCalibration = savedCalibration
        val captureRatio = selectedPhotoOutputRatio
        val targetLens = if (captureZoom < 1.0f) {
            Camera2Controller.Lens.ULTRAWIDE
        } else {
            Camera2Controller.Lens.WIDE
        }

        cameraController.captureStillPhoto(targetLens) { jpegBytes, sensorOrientation, appliedIspZoom ->
            if (jpegBytes != null && jpegBytes.isNotEmpty()) {
                Thread({
                    val savedLocation = processAndSaveFullResJpeg(
                        jpegBytes = jpegBytes,
                        sensorOrientation = sensorOrientation,
                        lens = targetLens,
                        zoom = captureZoom,
                        appliedIspZoom = appliedIspZoom,
                        focusDiopters = captureFocusDiopters,
                        calibration = captureCalibration,
                        outputRatio = captureRatio
                    )
                    if (savedLocation != null) {
                        notifyPhotoCaptureFinished(savedLocation)
                    } else {
                        fallbackToGlPhotoCapture(captureRatio)
                    }
                }, "PhotoFullResSaveThread").start()
            } else {
                fallbackToGlPhotoCapture(captureRatio)
            }
        }
    }

    private fun fallbackToGlPhotoCapture(outputRatio: PhotoOutputRatio) {
        renderer.capturePhotoFrame { buffer: ByteBuffer, width: Int, height: Int ->
            Thread({
                var glBitmap: Bitmap? = null
                var cropped: Bitmap? = null
                val savedLocation = try {
                    glBitmap = Bitmap.createBitmap(width, height, Bitmap.Config.ARGB_8888).apply {
                        copyPixelsFromBuffer(buffer)
                    }
                    cropped = cropBitmapForZoomParallaxAndRatio(
                        source = glBitmap,
                        zoomScale = 1.0f,
                        offsetX = 0.0f,
                        offsetY = 0.0f,
                        outputRatio = outputRatio
                    )
                    saveBitmapJpegToGallery(cropped)
                } catch (_: Exception) {
                    null
                } finally {
                    if (cropped != null && cropped !== glBitmap) cropped.recycle()
                    glBitmap?.recycle()
                }
                notifyPhotoCaptureFinished(savedLocation)
            }, "PhotoGlFallbackThread").start()
        }
    }

    private fun notifyPhotoCaptureFinished(savedLocation: String?) {
        runOnUiThread {
            isCapturingPhoto = false
            if (savedLocation != null) {
                Toast.makeText(
                    this,
                    "Foto tersimpan di $savedLocation",
                    Toast.LENGTH_SHORT
                ).show()
            } else {
                Toast.makeText(this, "Gagal menyimpan foto.", Toast.LENGTH_SHORT).show()
            }
        }
    }

    private fun processAndSaveFullResJpeg(
        jpegBytes: ByteArray,
        sensorOrientation: Int,
        lens: Camera2Controller.Lens,
        zoom: Float,
        appliedIspZoom: Float,
        focusDiopters: Float,
        calibration: ParallaxCalibration,
        outputRatio: PhotoOutputRatio
    ): String? {
        var decoded: Bitmap? = null
        var upright: Bitmap? = null
        var cropped: Bitmap? = null
        return try {
            decoded = BitmapFactory.decodeByteArray(jpegBytes, 0, jpegBytes.size) ?: return null
            val exifOrientation = try {
                ExifInterface(ByteArrayInputStream(jpegBytes)).getAttributeInt(
                    ExifInterface.TAG_ORIENTATION,
                    ExifInterface.ORIENTATION_UNDEFINED
                )
            } catch (_: Exception) {
                ExifInterface.ORIENTATION_UNDEFINED
            }

            upright = normalizeBitmapToPortrait(decoded, exifOrientation, sensorOrientation)

            val scale: Float
            val offsetX: Float
            val offsetY: Float
            if (lens == Camera2Controller.Lens.ULTRAWIDE) {
                val denom = (calibration.nearDiopter - calibration.farDiopter).coerceAtLeast(0.25f)
                val tFocus = ((focusDiopters - calibration.farDiopter) / denom).coerceIn(0f, 1f)
                val activeOffsetX =
                    calibration.farOffsetX + (calibration.nearOffsetX - calibration.farOffsetX) * tFocus
                val activeOffsetY =
                    calibration.farOffsetY + (calibration.nearOffsetY - calibration.farOffsetY) * tFocus
                val activeScale =
                    (calibration.farScale + (calibration.nearScale - calibration.farScale) * tFocus)
                        .coerceAtLeast(1.0f)

                val tZoom = ((zoom.toFloat() - SmoothGlRenderer.MIN_ZOOM) / 0.4f).coerceIn(0f, 1f)
                scale = 1.0f + (activeScale - 1.0f) * tZoom
                val maxSafeShift = (scale - 1.0f).coerceAtLeast(0f)
                offsetX = (activeOffsetX * tZoom).coerceIn(-maxSafeShift, maxSafeShift)
                offsetY = (activeOffsetY * tZoom).coerceIn(-maxSafeShift, maxSafeShift)
            } else {
                scale = (zoom.coerceAtLeast(1.0f) / appliedIspZoom.coerceAtLeast(1.0f)).coerceAtLeast(1.0f)
                offsetX = 0.0f
                offsetY = 0.0f
            }

            cropped = cropBitmapForZoomParallaxAndRatio(
                source = upright,
                zoomScale = scale,
                offsetX = offsetX,
                offsetY = offsetY,
                outputRatio = outputRatio
            )
            saveBitmapJpegToGallery(cropped)
        } catch (_: Exception) {
            null
        } finally {
            if (cropped != null && cropped !== upright && cropped !== decoded) cropped.recycle()
            if (upright != null && upright !== decoded) upright.recycle()
            decoded?.recycle()
        }
    }

    private fun normalizeBitmapToPortrait(
        bitmap: Bitmap,
        exifOrientation: Int,
        sensorOrientation: Int
    ): Bitmap {
        val matrix = AndroidMatrix()
        when (exifOrientation) {
            ExifInterface.ORIENTATION_ROTATE_90 -> matrix.postRotate(90f)
            ExifInterface.ORIENTATION_ROTATE_180 -> matrix.postRotate(180f)
            ExifInterface.ORIENTATION_ROTATE_270 -> matrix.postRotate(270f)
            ExifInterface.ORIENTATION_FLIP_HORIZONTAL -> matrix.postScale(-1f, 1f)
            ExifInterface.ORIENTATION_FLIP_VERTICAL -> matrix.postScale(1f, -1f)
            ExifInterface.ORIENTATION_TRANSPOSE -> {
                matrix.postRotate(90f)
                matrix.postScale(-1f, 1f)
            }
            ExifInterface.ORIENTATION_TRANSVERSE -> {
                matrix.postRotate(270f)
                matrix.postScale(-1f, 1f)
            }
            else -> {
                if (bitmap.width > bitmap.height && (sensorOrientation == 90 || sensorOrientation == 270)) {
                    matrix.postRotate(sensorOrientation.toFloat())
                } else {
                    return bitmap
                }
            }
        }
        return Bitmap.createBitmap(bitmap, 0, 0, bitmap.width, bitmap.height, matrix, true)
    }

    private fun cropBitmapForZoomParallaxAndRatio(
        source: Bitmap,
        zoomScale: Float,
        offsetX: Float,
        offsetY: Float,
        outputRatio: PhotoOutputRatio
    ): Bitmap {
        val w = source.width
        val h = source.height
        val s = zoomScale.coerceAtLeast(1.0f)

        val zoomW = w / s
        val zoomH = h / s
        val centerX = w * (0.5f - offsetX / (2f * s))
        val centerY = h * (0.5f + offsetY / (2f * s))

        val baseAspect = zoomW / zoomH
        val targetAspect = outputRatio.portraitAspect
        val finalW: Int
        val finalH: Int
        if (targetAspect < baseAspect) {
            finalH = zoomH.roundToInt().coerceIn(1, h)
            finalW = (zoomH * targetAspect).roundToInt().coerceIn(1, w)
        } else {
            finalW = zoomW.roundToInt().coerceIn(1, w)
            finalH = (zoomW / targetAspect).roundToInt().coerceIn(1, h)
        }

        if (finalW == w && finalH == h) {
            return source
        }
        val left = (centerX - finalW * 0.5f).roundToInt().coerceIn(0, (w - finalW).coerceAtLeast(0))
        val top = (centerY - finalH * 0.5f).roundToInt().coerceIn(0, (h - finalH).coerceAtLeast(0))
        return Bitmap.createBitmap(source, left, top, finalW, finalH)
    }

    private fun triggerShutterFlashAnimation() {
        viewShutterFlash.animate().cancel()
        viewShutterFlash.visibility = View.VISIBLE
        viewShutterFlash.alpha = 0.85f
        viewShutterFlash.animate()
            .alpha(0f)
            .setDuration(140L)
            .withEndAction {
                viewShutterFlash.visibility = View.GONE
            }
            .start()
    }

    private fun saveBitmapJpegToGallery(bitmap: Bitmap): String? {
        return try {
            val timestamp = SimpleDateFormat("yyyyMMdd_HHmmss_SSS", Locale.US).format(Date())
            val fileName = "IMG_$timestamp.jpg"

            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                val values = ContentValues().apply {
                    put(MediaStore.Images.Media.DISPLAY_NAME, fileName)
                    put(MediaStore.Images.Media.MIME_TYPE, "image/jpeg")
                    put(
                        MediaStore.Images.Media.RELATIVE_PATH,
                        "${Environment.DIRECTORY_PICTURES}/$PHOTO_ALBUM_FOLDER"
                    )
                    put(MediaStore.Images.Media.IS_PENDING, 1)
                }
                val resolver = contentResolver
                val uri = resolver.insert(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, values)
                    ?: return null
                val compressed = resolver.openOutputStream(uri)?.use { out ->
                    bitmap.compress(Bitmap.CompressFormat.JPEG, PHOTO_JPEG_QUALITY, out)
                } ?: false

                if (compressed) {
                    val readyValues = ContentValues().apply {
                        put(MediaStore.Images.Media.IS_PENDING, 0)
                    }
                    resolver.update(uri, readyValues, null, null)
                    "${Environment.DIRECTORY_PICTURES}/$PHOTO_ALBUM_FOLDER"
                } else {
                    resolver.delete(uri, null, null)
                    null
                }
            } else {
                val dir = File(
                    getExternalFilesDir(Environment.DIRECTORY_PICTURES),
                    PHOTO_ALBUM_FOLDER
                ).apply { mkdirs() }
                val file = File(dir, fileName)
                file.outputStream().use { out ->
                    bitmap.compress(Bitmap.CompressFormat.JPEG, PHOTO_JPEG_QUALITY, out)
                }
                MediaScannerConnection.scanFile(
                    this,
                    arrayOf(file.absolutePath),
                    arrayOf("image/jpeg"),
                    null
                )
                file.absolutePath
            }
        } catch (e: Exception) {
            null
        }
    }

    private fun startVideoRecording() {
        if (isCalibrationMode) return
        if (!hasAudioPermission()) {
            Toast.makeText(this, "Izin mikrofon diperlukan untuk merekam suara.", Toast.LENGTH_SHORT).show()
            requestCameraAndAudioPermissions()
            return
        }

        // Use temp file for Action Mode raw recording
        val tempFilePath = if (isActionModeEnabled) {
            val cacheDir = cacheDir
            File(cacheDir, "action_raw_${System.currentTimeMillis()}.mp4").absolutePath
        } else null

        val inputSurface = videoRecorder.start(
            width = selectedStreamSize.width,
            height = selectedStreamSize.height,
            fps = selectedFps,
            outputFilePath = tempFilePath
        )
        if (inputSurface == null) {
            Toast.makeText(this, "Gagal memulai perekaman video.", Toast.LENGTH_SHORT).show()
            return
        }

        renderer.startRecording(
            inputSurface = inputSurface,
            startTimeNs = videoRecorder.recordingStartTimeNs,
            width = selectedStreamSize.width,
            height = selectedStreamSize.height
        )
        
        // Start Action Mode recording data collection if in Action Mode
        if (isActionModeEnabled && tempFilePath != null) {
            renderer.startActionModeRecording(tempFilePath)
        }

        cameraController.setRecordingActive(true)
        recordingUiStartElapsedMs = SystemClock.elapsedRealtime()
        tvRecordingTimer.text = "REC 00:00"
        tvRecordingTimer.visibility = View.VISIBLE
        updateRecordButtonUi(recording = true)
        mainHandler.removeCallbacks(timerTicker)
        mainHandler.post(timerTicker)
    }

    private fun stopVideoRecording() {
        if (!videoRecorder.isRecording) return
        mainHandler.removeCallbacks(timerTicker)
        renderer.stopRecordingSync()
        
        // Capture Action Mode recording data BEFORE stopping video recorder
        // to ensure all gyro samples and frame timestamps are captured before encoder flushes
        val actionModeRecordingData = if (isActionModeEnabled) {
            renderer.stopActionModeRecording()
        } else null
        
        val savedPath = videoRecorder.stop()
        
        cameraController.setRecordingActive(false)

        tvRecordingTimer.visibility = View.GONE
        updateRecordButtonUi(recording = false)

        if (isActionModeEnabled) {
            if (actionModeRecordingData != null) {
                val (rawPath, dataPair) = actionModeRecordingData
                val (frameTimestamps, gyroSamples) = dataPair
                Log.i("ActionMode", "ActionMode stop: path=$savedPath frames=${frameTimestamps.size} gyro=${gyroSamples.size}")
                // Post-stabilization will be triggered via callback
                // Don't show toast here, it will be shown after post-stabilization
            } else {
                Log.w("ActionMode", "ActionMode recording data is null - fallback to raw video")
                // If recording data is null, fall back to raw video path
                // The callback onActionModeRecordingStop would have been invoked with the raw path
            }
        } else if (savedPath != null) {
            Toast.makeText(this, "Video tersimpan di $savedPath", Toast.LENGTH_SHORT).show()
        } else {
            Toast.makeText(this, "Gagal menyimpan video.", Toast.LENGTH_SHORT).show()
        }
    }

    private fun updateRecordButtonUi(recording: Boolean) {
        val lp = recordButtonInner.layoutParams
        when {
            isPhotoMode -> {
                lp.width = dpToPx(54)
                lp.height = dpToPx(54)
                recordButtonInner.setBackgroundResource(R.drawable.bg_shutter_photo)
            }
            recording -> {
                lp.width = dpToPx(24)
                lp.height = dpToPx(24)
                recordButtonInner.setBackgroundResource(R.drawable.bg_record_stop)
            }
            else -> {
                lp.width = dpToPx(52)
                lp.height = dpToPx(52)
                recordButtonInner.setBackgroundResource(R.drawable.bg_record_dot)
            }
        }
        recordButtonInner.layoutParams = lp

        btnResolution.isEnabled = !recording
        btnFps.isEnabled = !recording
        btnResolution.alpha = if (recording) 0.4f else 1.0f
        btnFps.alpha = if (recording) 0.4f else 1.0f
        if (::tvFocusStatus.isInitialized) {
            updateFocusStatusUi()
        }
    }

    private fun updateToolbarButtonsUi() {
        val activeGold = Color.parseColor("#FFFFD60A")
        val inactiveWhite = Color.parseColor("#CCFFFFFF")
        val pillWhite = Color.parseColor("#F2FFFFFF")

        btnGrid.setTextColor(if (isGridEnabled) activeGold else inactiveWhite)
        btnTorch.setTextColor(if (isTorchEnabled) activeGold else inactiveWhite)

        val evActive = layoutEvPanel.visibility == View.VISIBLE || abs(currentEvStops) > 0.05f
        btnEv.setTextColor(if (evActive) activeGold else inactiveWhite)
        btnCalib.setTextColor(
            if (parallaxMode == ParallaxMode.STATIC_CALIBRATION) {
                activeGold
            } else {
                Color.parseColor("#FFE6B800")
            }
        )
        if (::btnCheckParallax.isInitialized) {
            btnCheckParallax.setTextColor(
                if (parallaxMode == ParallaxMode.AUTO_CHECK) {
                    activeGold
                } else {
                    Color.parseColor("#FFE6B800")
                }
            )
        }

        btnResolution.text = if (selectedStreamSize.width >= 1920) "1080p" else "720p"
        btnResolution.setTextColor(pillWhite)

        btnFps.text = "${selectedFps}fps"
        btnFps.setTextColor(pillWhite)

        btnEis.text = if (isEisEnabled) "EIS: ON" else "EIS: OFF"
        btnEis.setTextColor(if (isEisEnabled) activeGold else Color.parseColor("#FFE6B800"))

        if (::btnZoomCurve.isInitialized) {
            val curveActive = ::layoutZoomCurvePanel.isInitialized &&
                layoutZoomCurvePanel.visibility == View.VISIBLE
            btnZoomCurve.setTextColor(if (curveActive) activeGold else inactiveWhite)
        }

        // Video Pro button state
        if (::btnVideoPro.isInitialized) {
            val videoProActive = layoutVideoProPanel.visibility == View.VISIBLE
            btnVideoPro.setTextColor(if (videoProActive) activeGold else Color.parseColor("#FFE6B800"))
        }

        // Action Mode button state
        if (::btnActionMode.isInitialized) {
            btnActionMode.setTextColor(if (isActionModeEnabled) activeGold else Color.parseColor("#FFE6B800"))
        }

        updateDebugPanelUi()

        val recording = ::videoRecorder.isInitialized && videoRecorder.isRecording
        btnResolution.isEnabled = !recording
        btnFps.isEnabled = !recording
        btnResolution.alpha = if (recording) 0.4f else 1.0f
        btnFps.alpha = if (recording) 0.4f else 1.0f
    }

    private fun updateEvLabel() {
        val sign = if (currentEvStops > 0.05f) "+" else ""
        tvEvValueLabel.text = String.format(Locale.US, "%s%.1f EV", sign, currentEvStops)
    }

    private fun maybeSwitchHotSwapLens(zoom: Float) {
        val isNowUltra = zoom < 1.0f
        if (isNowUltra != lastHotSwapIsUltra) {
            lastHotSwapIsUltra = isNowUltra
            if (operatingMode == Camera2Controller.OperatingMode.FAST_HOT_SWAP) {
                val targetLens = if (isNowUltra) {
                    Camera2Controller.Lens.ULTRAWIDE
                } else {
                    Camera2Controller.Lens.WIDE
                }
                cameraController.switchLens(targetLens)
            }
        }
    }

    override fun onResume() {
        super.onResume()
        isResumed = true
        glSurfaceView.onResume()
        if (isCalibrationMode) {
            mainHandler.removeCallbacks(calibStatusTicker)
            mainHandler.post(calibStatusTicker)
        }
        mainHandler.removeCallbacks(focusStatusTicker)
        mainHandler.post(focusStatusTicker)

        // Create dedicated gyro thread in onResume and register gyroscope listener with non-null handler
        firstGyroThreadNameAfterResume = null
        gyroThread?.quitSafely()
        val thread = HandlerThread("GyroEisThread", android.os.Process.THREAD_PRIORITY_URGENT_DISPLAY)
        thread.start()
        gyroThread = thread
        val handler = android.os.Handler(thread.looper)
        gyroHandler = handler
        gyroscope?.let { sensor ->
            sensorManager.registerListener(gyroListener, sensor, SensorManager.SENSOR_DELAY_FASTEST, 0, handler)
        }
        
        // Ensure EIS state is synced on resume
        renderer.updateEisEnabled(isEisEnabled)
        renderer.setEisRollTestMode(selectedRollTestMode)
        renderer.setEisRollSignFlip(selectedRollSignFlip)
        renderer.setRsV2Enabled(isRsV2Enabled)
        applyEisSettingsToRenderer()
        renderer.setActionModeEnabled(isActionModeEnabled, SmoothGlRenderer.ACTION_MODE_CROP_SCALE)
        
        // Update display rotation for gyro axis remapping
        updateDisplayRotation()

        if (hasCameraPermission()) {
            layoutPermission.visibility = View.GONE
            maybeStartCamera()
            if (!hasAudioPermission() && !hasRequestedInitialPermissions) {
                hasRequestedInitialPermissions = true
                requestCameraAndAudioPermissions()
            }
        } else {
            layoutPermission.visibility = View.VISIBLE
            if (!hasRequestedInitialPermissions) {
                hasRequestedInitialPermissions = true
                requestCameraAndAudioPermissions()
            }
        }
    }
    
    private fun updateDisplayRotation() {
        val rotation = windowManager.defaultDisplay.rotation
        val rotationDegrees = when (rotation) {
            Surface.ROTATION_0 -> 0
            Surface.ROTATION_90 -> 90
            Surface.ROTATION_180 -> 180
            Surface.ROTATION_270 -> 270
            else -> 0
        }
        renderer.setDisplayRotation(rotationDegrees)
    }
    
    override fun onConfigurationChanged(newConfig: Configuration) {
        super.onConfigurationChanged(newConfig)
        updateDisplayRotation()
    }

    override fun onPause() {
        isResumed = false
        isCapturingPhoto = false
        mainHandler.removeCallbacks(calibStatusTicker)
        mainHandler.removeCallbacks(focusStatusTicker)
        if (videoRecorder.isRecording) {
            stopVideoRecording()
        }
        cameraController.stop()
        wideSurface = null
        ultraSurface = null
        glSurfaceView.onPause()
        
        // Unregister gyroscope sensor
        sensorManager.unregisterListener(gyroListener)
        
        // Shutdown gyro thread
        gyroThread?.quitSafely()
        gyroThread = null
        gyroHandler = null
        
        super.onPause()
    }

    override fun onDestroy() {
        mainHandler.removeCallbacks(timerTicker)
        mainHandler.removeCallbacks(calibStatusTicker)
        mainHandler.removeCallbacks(focusStatusTicker)
        renderer.release()
        wideSurface = null
        ultraSurface = null
        super.onDestroy()
    }

    override fun onLensesDetected(wideId: String, ultrawideId: String?) {
        runOnUiThread {
            val uwAvailable = ultrawideId != null
            zoomControlView.isUltrawideAvailable = uwAvailable
            if (::renderer.isInitialized) {
                renderer.setUltrawideEnabled(uwAvailable)
            }
            updateStatusUi()
        }
    }

    override fun onOperatingModeChanged(
        mode: Camera2Controller.OperatingMode,
        streamSize: Size
    ) {
        runOnUiThread {
            operatingMode = mode
            updateStatusUi()
        }
    }

    override fun onStreamSizeChanged(streamSize: Size) {
        renderer.setStreamSize(streamSize)
        runOnUiThread {
            if (!isPhotoMode && !isCalibrationMode && selectedStreamSize != streamSize) {
                selectedStreamSize = streamSize
                updateToolbarButtonsUi()
            }
        }
    }

    override fun onCameraSessionArmed(
        lens: Camera2Controller.Lens,
        cameraId: String,
        sensorOrientation: Int
    ) {
        renderer.setCameraSessionArmed(lens, sensorOrientation)
    }

    override fun onLensCapabilitiesReady(
        lens: Camera2Controller.Lens,
        minFocusDistance: Float,
        exposureRangeNs: Range<Long>?,
        isoRange: Range<Int>?
    ) {
        runOnUiThread {
            if (lens == Camera2Controller.Lens.WIDE) {
                if (minFocusDistance > 0f) {
                    wideMinFocusDistance = minFocusDistance
                }
                wideExposureRange = exposureRangeNs
                wideIsoRange = isoRange
            } else {
                ultraExposureRange = exposureRangeNs
                ultraIsoRange = isoRange
            }
            refreshActiveHardwareStepLists()
            if (isPhotoMode) {
                updatePhotoProPanelUi()
            }
        }
    }

    override fun onWideFocusDistanceChanged(focusDiopters: Float) {
        latestFocusDiopters = focusDiopters
        if (isCalibrationMode) {
            val nowMs = SystemClock.uptimeMillis()
            if (nowMs - lastFocusUiUpdateMs >= CALIB_FOCUS_UI_UPDATE_MS) {
                lastFocusUiUpdateMs = nowMs
                runOnUiThread { updateCalibFocusIndicator() }
            }
        }
    }

    override fun onCameraFrameIspZoom(
        lens: Camera2Controller.Lens,
        sensorTimestampNs: Long,
        zoomRatio: Float,
        confirmed: Boolean
    ) {
        renderer.recordFrameIspZoom(lens, sensorTimestampNs, zoomRatio, confirmed)
    }

    override fun onCameraCaptureTiming(
        lens: Camera2Controller.Lens,
        sensorTimestampNs: Long,
        rollingShutterSkewNs: Long,
        exposureTimeNs: Long,
        frameDurationNs: Long
    ) {
        if (!::renderer.isInitialized) return
        renderer.recordCaptureTiming(
            lens,
            sensorTimestampNs,
            rollingShutterSkewNs,
            exposureTimeNs,
            frameDurationNs
        )
    }

    override fun onCameraError(message: String) {
        runOnUiThread {
            Toast.makeText(this, message, Toast.LENGTH_SHORT).show()
        }
    }

    private fun maybeStartCamera() {
        val sWide = wideSurface ?: return
        val sUltra = ultraSurface ?: return
        if (!sWide.isValid || !sUltra.isValid) return
        val initialLens = if (isActionModeEnabled || displayedZoom < 1.0f) {
            Camera2Controller.Lens.ULTRAWIDE
        } else {
            Camera2Controller.Lens.WIDE
        }
        val initialZoom = if (isActionModeEnabled) {
            SmoothGlRenderer.MIN_ZOOM
        } else {
            displayedZoom
        }
        cameraController.start(
            wideSurface = sWide,
            ultraSurface = sUltra,
            initialLens = initialLens,
            initialZoom = initialZoom,
            streamSize = selectedStreamSize,
            fps = selectedFps
        )
    }

    private fun updateStatusUi() {
        if (isCalibrationMode) {
            tvActiveLensStatus.text = if (isParallaxCheckMode) {
                "CEK PARALLAX (AUTO)\n[Onion-Skin 50/50]"
            } else {
                "KALIBRASI PARALLAX (STATIS)\n[Onion-Skin 50/50]"
            }
            return
        }

        val actionDisplayActive = ::renderer.isInitialized && renderer.isActionModeDisplayActive
        val isUltra = actionDisplayActive || displayedZoom < 1.0f
        val lensName = if (isUltra) "ULTRA" else "WIDE"
        val lensId = if (isUltra) {
            cameraController.ultrawideCameraId ?: cameraController.wideCameraId
        } else {
            cameraController.wideCameraId
        }

        val effectiveZoom = if (actionDisplayActive) 1.0f else displayedZoom
        val displayTenths = if (!actionDisplayActive && effectiveZoom < 1.0f) {
            floor(effectiveZoom * 10f + 0.05f).toInt().coerceIn(6, 9)
        } else {
            (effectiveZoom * 10f).roundToInt().coerceIn(10, 50)
        }
        val zoomText = if (actionDisplayActive) {
            "Action 1.3x (20mm)"
        } else {
            String.format(Locale.US, "%.1fx", displayTenths / 10f)
        }

        val modeText = when (operatingMode) {
            Camera2Controller.OperatingMode.DETECTING -> "[Mode: Probing Dual-ISP...]"
            Camera2Controller.OperatingMode.DUAL_ISP_INSTANT -> "[Mode: Dual-ISP Instant]"
            Camera2Controller.OperatingMode.FAST_HOT_SWAP -> "[Mode: Fast Hot-Swap]"
        }

        val newStatus = "Zoom: $zoomText | Lens: $lensName (ID $lensId)\n$modeText"
        if (tvActiveLensStatus.text?.toString() != newStatus) {
            tvActiveLensStatus.text = newStatus
        }
    }

    private fun hasCameraPermission(): Boolean {
        return ContextCompat.checkSelfPermission(this, Manifest.permission.CAMERA) ==
            PackageManager.PERMISSION_GRANTED
    }

    private fun hasAudioPermission(): Boolean {
        return ContextCompat.checkSelfPermission(this, Manifest.permission.RECORD_AUDIO) ==
            PackageManager.PERMISSION_GRANTED
    }

    private fun requestCameraAndAudioPermissions() {
        requestPermissionsLauncher.launch(
            arrayOf(
                Manifest.permission.CAMERA,
                Manifest.permission.RECORD_AUDIO
            )
        )
    }

    private fun configureEdgeToEdge() {
        WindowCompat.setDecorFitsSystemWindows(window, false)
        WindowInsetsControllerCompat(window, window.decorView).apply {
            isAppearanceLightStatusBars = false
            isAppearanceLightNavigationBars = false
        }
    }

    private fun applySystemBarInsets() {
        val baseTopMargin = dpToPx(8)
        val baseBottomMargin = dpToPx(4)
        val baseCalibBottomMargin = dpToPx(14)

        ViewCompat.setOnApplyWindowInsetsListener(findViewById(R.id.rootContainer)) { _, insets ->
            val sysBars = insets.getInsets(WindowInsetsCompat.Type.systemBars())

            (layoutTopOverlay.layoutParams as? FrameLayout.LayoutParams)?.let { lp ->
                lp.topMargin = sysBars.top + baseTopMargin
                layoutTopOverlay.layoutParams = lp
            }
            (layoutBottomControls.layoutParams as? FrameLayout.LayoutParams)?.let { lp ->
                lp.bottomMargin = sysBars.bottom + baseBottomMargin
                layoutBottomControls.layoutParams = lp
            }
            (layoutCalibPanel.layoutParams as? FrameLayout.LayoutParams)?.let { lp ->
                lp.bottomMargin = sysBars.bottom + baseCalibBottomMargin
                layoutCalibPanel.layoutParams = lp
            }
            insets
        }
    }

    private fun dpToPx(dp: Int): Int {
        return (dp * resources.displayMetrics.density).toInt()
    }
}

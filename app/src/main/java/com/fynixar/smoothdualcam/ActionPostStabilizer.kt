package com.fynixar.smoothdualcam

import android.content.Context
import android.media.MediaCodec
import android.media.MediaCodecInfo
import android.media.MediaExtractor
import android.media.MediaFormat
import android.media.MediaMuxer
import android.opengl.EGL14
import android.opengl.EGLConfig as AndroidEGLConfig
import android.opengl.EGLContext as AndroidEGLContext
import android.opengl.EGLDisplay as AndroidEGLDisplay
import android.opengl.EGLExt
import android.opengl.EGLSurface
import android.opengl.GLES11Ext
import android.opengl.GLES20
import android.opengl.GLSurfaceView
import android.opengl.Matrix
import android.os.Build
import android.os.Environment
import android.content.ContentValues
import android.provider.MediaStore
import android.util.Log
import android.util.Size
import android.view.Surface
import androidx.core.content.ContextCompat
import java.io.File
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.nio.FloatBuffer
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.exp
import kotlin.math.max
import kotlin.math.min
import kotlin.math.pow
import kotlin.math.sin
import kotlin.math.sqrt
import kotlin.math.tan
import kotlin.math.tanh

/**
 * Action Mode Post-Recording Zero-Phase Stabilizer
 *
 * Performs two-pass forward-backward (filtfilt) trajectory smoothing on recorded
 * gyroscope data, then re-renders the video with OpenGL using the smoothed
 * stabilization matrices. This eliminates phase lag and post-pan rebound drift.
 */
class ActionPostStabilizer(private val context: Context) {

    private val TAG = "ActionPostStabilizer"

    // EGL for offscreen rendering
    private var eglDisplay: AndroidEGLDisplay = EGL14.EGL_NO_DISPLAY
    private var eglContext: AndroidEGLContext = EGL14.EGL_NO_CONTEXT
    private var pbufferSurface: EGLSurface = EGL14.EGL_NO_SURFACE
    private var eglConfig: AndroidEGLConfig? = null
    private var renderer: PostStabilizerRenderer? = null

    // Stabilization parameters
    private var cropScale = 1.375f
    private var rollSignFlip = false

    // Ultra-wide sensor params (portrait)
    private val halfFovX = 0.5594f  // ULTRA_HALF_FOV_SHORT_RAD
    private val halfFovY = 0.8389f  // ULTRA_HALF_FOV_LONG_RAD
    private val sensorOrientation = 90
    private val displayRotation = 0

    // Rolling shutter
    private val rollingShutterSkewNs = 14_500_000L  // 14.5 ms for 1080p ultrawide
    private val ultraRsFactor = 0.65f

    // Smoothing time constants
    private val tauPitchYaw = 0.55f  // seconds (real-time)
    private val tauRoll = 0.65f      // seconds (real-time)
    private val tauPitchYawPost = 0.65f  // seconds (post-stabilization, stronger)
    private val tauRollPost = 0.75f      // seconds (post-stabilization, stronger)
    private val blackEdgeMargin = SmoothGlRenderer.SAFE_EDGE_LIMIT

    // Action Mode constants matching SmoothGlRenderer.kt
    private val ASPECT_RATIO = 9.0f / 16.0f  // portrait 9:16
    private val CROP_SCALE = 1.375f  // 22mm / 16mm
    private val MAX_ROLL_RAD = 0.2138f  // ~12.25°, geometric limit for 1.375x crop at 9:16

    interface ProgressCallback {
        fun onProgress(progress: Float, status: String)  // progress 0.0f - 1.0f
    }

    /**
     * Stabilizes the raw Action Mode video using recorded gyro data.
     * Returns path to stabilized video file, or null on failure.
     */
    fun stabilize(
        rawVideoPath: String,
        frameTimestampsNs: List<Long>,
        gyroSamples: List<SmoothGlRenderer.ActionModeGyroSample>,
        cropScale: Float,
        rollSignFlip: Boolean,
        progressCallback: ProgressCallback
    ): String? {
        this.cropScale = cropScale
        this.rollSignFlip = rollSignFlip

        try {
            // Initialize EGL offscreen context
            progressCallback.onProgress(0.05f, "Menginisialisasi OpenGL offscreen...")
            initEglContext()

            // Step 1: Integrate gyro samples to get raw camera angles per frame
            progressCallback.onProgress(0.15f, "Mengintegrasikan data gyroscope...")
            val rawAngles = integrateGyroToFrameAngles(frameTimestampsNs, gyroSamples)
            if (rawAngles.isEmpty()) {
                throw IllegalStateException("No valid frame angles computed")
            }

            // Step 2: Zero-phase forward-backward smoothing (filtfilt)
            progressCallback.onProgress(0.35f, "Menerapkan zero-phase smoothing...")
            val smoothAngles = filtfiltSmooth(rawAngles)

            // Step 3: Compute per-frame stabilization correction
            progressCallback.onProgress(0.55f, "Menghitung koreksi stabilisasi...")
            val corrections = computeCorrections(rawAngles, smoothAngles)

            // Step 4: Apply rolling shutter shear per strip
            progressCallback.onProgress(0.65f, "Menerapkan rolling shutter shear...")
            val stripCorrections = applyRollingShutterShear(corrections, frameTimestampsNs)

            // Step 5: Re-render video with stabilization
            progressCallback.onProgress(0.75f, "Mere-render video dengan stabilisasi...")
            val outputPath = reRenderVideo(rawVideoPath, stripCorrections, frameTimestampsNs, progressCallback)

            return outputPath

        } catch (e: Exception) {
            Log.e(TAG, "Stabilization failed", e)
            return null
        } finally {
            releaseEglContext()
        }
    }

    private fun initEglContext() {
        val display = EGL14.eglGetDisplay(EGL14.EGL_DEFAULT_DISPLAY)
        val version = IntArray(2)
        if (!EGL14.eglInitialize(display, version, 0, version, 1)) {
            throw RuntimeException("eglInitialize failed")
        }
        eglDisplay = display

        val configAttribs = intArrayOf(
            EGL14.EGL_RED_SIZE, 8,
            EGL14.EGL_GREEN_SIZE, 8,
            EGL14.EGL_BLUE_SIZE, 8,
            EGL14.EGL_ALPHA_SIZE, 8,
            EGL14.EGL_DEPTH_SIZE, 0,
            EGL14.EGL_STENCIL_SIZE, 0,
            EGL14.EGL_SAMPLE_BUFFERS, 0,
            EGL14.EGL_SAMPLES, 0,
            EGL14.EGL_RENDERABLE_TYPE, EGL14.EGL_OPENGL_ES2_BIT,
            0x3142, 1,  // EGL_RECORDABLE_ANDROID
            EGL14.EGL_NONE
        )
        val configs = arrayOfNulls<AndroidEGLConfig>(1)
        val numConfigs = IntArray(1)
        if (!EGL14.eglChooseConfig(display, configAttribs, 0, configs, 0, 1, numConfigs, 0) || numConfigs[0] == 0) {
            throw RuntimeException("eglChooseConfig failed")
        }
        eglConfig = configs[0]

        val contextAttribs = intArrayOf(EGL14.EGL_CONTEXT_CLIENT_VERSION, 2, EGL14.EGL_NONE)
        eglContext = EGL14.eglCreateContext(display, eglConfig!!, EGL14.EGL_NO_CONTEXT, contextAttribs, 0)
        if (eglContext == EGL14.EGL_NO_CONTEXT) {
            throw RuntimeException("eglCreateContext failed: 0x${Integer.toHexString(EGL14.eglGetError())}")
        }

        // Create a dummy pbuffer surface for initialization
        val pbufferAttribs = intArrayOf(EGL14.EGL_WIDTH, 1, EGL14.EGL_HEIGHT, 1, EGL14.EGL_NONE)
        pbufferSurface = EGL14.eglCreatePbufferSurface(display, eglConfig!!, pbufferAttribs, 0)

        if (!EGL14.eglMakeCurrent(display, pbufferSurface, pbufferSurface, eglContext)) {
            throw RuntimeException("eglMakeCurrent failed")
        }

        val postRenderer = PostStabilizerRenderer(
            cropScale = cropScale,
            halfFovX = halfFovX,
            halfFovY = halfFovY,
            sensorOrientation = sensorOrientation,
            displayRotation = displayRotation,
            rollingShutterSkewNs = rollingShutterSkewNs,
            ultraRsFactor = ultraRsFactor,
            rollSignFlip = rollSignFlip,
            blackEdgeMargin = blackEdgeMargin
        )
        postRenderer.initGL(display, eglContext)
        renderer = postRenderer
    }

    private fun releaseEglContext() {
        renderer?.release()
        renderer = null
        if (eglDisplay != EGL14.EGL_NO_DISPLAY) {
            EGL14.eglMakeCurrent(eglDisplay, EGL14.EGL_NO_SURFACE, EGL14.EGL_NO_SURFACE, EGL14.EGL_NO_CONTEXT)
            if (pbufferSurface != EGL14.EGL_NO_SURFACE) {
                EGL14.eglDestroySurface(eglDisplay, pbufferSurface)
                pbufferSurface = EGL14.EGL_NO_SURFACE
            }
            if (eglContext != EGL14.EGL_NO_CONTEXT) {
                EGL14.eglDestroyContext(eglDisplay, eglContext)
                eglContext = EGL14.EGL_NO_CONTEXT
            }
            EGL14.eglTerminate(eglDisplay)
            eglDisplay = EGL14.EGL_NO_DISPLAY
        }
    }

    /**
     * Integrates gyro samples to cumulative camera angles at each video frame timestamp.
     * Uses the same bias-compensated remapped gyro data as the real-time EIS.
     *
     * IMPORTANT: Frame timestamps from SurfaceTexture are at start-of-frame.
     * For proper stabilization, we must target mid-frame exposure:
     * targetTs = frameTs + gyroLookupOffsetUltraNs (20_287_403L ns).
     * This matches the real-time EIS pipeline's mid-frame lookup.
     */
    private fun integrateGyroToFrameAngles(
        frameTimestampsNs: List<Long>,
        gyroSamples: List<SmoothGlRenderer.ActionModeGyroSample>
    ): List<FrameAngles> {
        if (gyroSamples.size < 2 || frameTimestampsNs.isEmpty()) return emptyList()

        // Sort gyro samples by timestamp
        val sortedGyro = gyroSamples.sortedBy { it.sensorTimestampNs }

        // Trapezoidal integration to get cumulative angles at each gyro sample
        var integratedPitch = 0.0
        var integratedYaw = 0.0
        var integratedRoll = 0.0
        var prevTs = sortedGyro[0].sensorTimestampNs

        val gyroAngles = mutableListOf<GyroAngleSample>()
        gyroAngles.add(GyroAngleSample(prevTs, 0.0, 0.0, 0.0))

        for (i in 1 until sortedGyro.size) {
            val sample = sortedGyro[i]
            val dt = (sample.sensorTimestampNs - prevTs) * 1e-9
            if (dt <= 0.0 || dt > 0.05) {
                // Skip large gaps
                prevTs = sample.sensorTimestampNs
                gyroAngles.add(GyroAngleSample(sample.sensorTimestampNs, integratedPitch, integratedYaw, integratedRoll))
                continue
            }

            // Integrate remapped gyro (already bias-compensated)
            integratedPitch += 0.5 * (sample.remappedWx + getLastWx(i-1, sortedGyro)) * dt
            integratedYaw += 0.5 * (sample.remappedWy + getLastWy(i-1, sortedGyro)) * dt
            integratedRoll += 0.5 * (sample.remappedWz + getLastWz(i-1, sortedGyro)) * dt

            gyroAngles.add(GyroAngleSample(sample.sensorTimestampNs, integratedPitch, integratedYaw, integratedRoll))
            prevTs = sample.sensorTimestampNs
        }

        // Interpolate to frame timestamps with mid-frame exposure offset
        // Real-time EIS uses: midFrameTimestampNs = frameTs + (exposureNs + skewNs)/2 + gyroOffsetNs
        // For 1080p Ultrawide: exposure ~10ms, skew ~14.5ms, gyroOffset ~0ms -> ~12.25ms
        // On this device, gyroLookupOffsetUltraNs = 20_287_403L captures the full pipeline latency
        val gyroLookupOffsetUltraNs = 20_287_403L

        val frameAngles = mutableListOf<FrameAngles>()
        var gyroIdx = 0

        for (frameTs in frameTimestampsNs) {
            // Target mid-frame exposure timestamp for stabilization lookup
            val targetTs = frameTs + gyroLookupOffsetUltraNs

            // Find two gyro samples bracketing this target timestamp
            while (gyroIdx + 1 < gyroAngles.size && gyroAngles[gyroIdx + 1].timestampNs <= targetTs) {
                gyroIdx++
            }

            var pitch: Double
            var yaw: Double
            var roll: Double

            if (gyroIdx == 0) {
                // Before first sample
                pitch = gyroAngles[0].pitch
                yaw = gyroAngles[0].yaw
                roll = gyroAngles[0].roll
            } else if (gyroIdx >= gyroAngles.size - 1) {
                // After last sample
                pitch = gyroAngles.last().pitch
                yaw = gyroAngles.last().yaw
                roll = gyroAngles.last().roll
            } else {
                // Interpolate
                val t1 = gyroAngles[gyroIdx].timestampNs
                val t2 = gyroAngles[gyroIdx + 1].timestampNs
                val t = if (t2 == t1) 0.0 else ((targetTs - t1).toDouble() / (t2 - t1))
                pitch = gyroAngles[gyroIdx].pitch + (gyroAngles[gyroIdx + 1].pitch - gyroAngles[gyroIdx].pitch) * t
                yaw = gyroAngles[gyroIdx].yaw + (gyroAngles[gyroIdx + 1].yaw - gyroAngles[gyroIdx].yaw) * t
                roll = gyroAngles[gyroIdx].roll + (gyroAngles[gyroIdx + 1].roll - gyroAngles[gyroIdx].roll) * t
            }

            frameAngles.add(FrameAngles(targetTs, pitch, yaw, roll))
        }

        return frameAngles
    }

    private fun getLastWx(idx: Int, samples: List<SmoothGlRenderer.ActionModeGyroSample>): Double {
        return if (idx >= 0 && idx < samples.size) samples[idx].remappedWx.toDouble() else 0.0
    }

    private fun getLastWy(idx: Int, samples: List<SmoothGlRenderer.ActionModeGyroSample>): Double {
        return if (idx >= 0 && idx < samples.size) samples[idx].remappedWy.toDouble() else 0.0
    }

    private fun getLastWz(idx: Int, samples: List<SmoothGlRenderer.ActionModeGyroSample>): Double {
        return if (idx >= 0 && idx < samples.size) samples[idx].remappedWz.toDouble() else 0.0
    }

    /**
     * Zero-phase forward-backward exponential smoothing (filtfilt).
     * Applies exponential smoothing forward, then backward, for zero phase lag.
     * Uses reflective boundary padding to avoid edge artifacts.
     *
     * Uses stronger tau values for Action Mode post-stabilization:
     * tauPitchYaw = 0.65f sec, tauRoll = 0.75f sec (vs real-time 0.55/0.65).
     * Pure gyroscope angles — no gravity sensor, no Horizon Lock.
     */
    private fun filtfiltSmooth(rawAngles: List<FrameAngles>): List<FrameAngles> {
        val n = rawAngles.size
        if (n < 3) return rawAngles

        // Reflective boundary padding to avoid edge artifacts
        // Pad length: min(30 frames, n-1) frames at each end
        val padLen = minOf(30, n - 1)
        val totalLen = n + 2 * padLen

        // Convert to padded arrays with reflective boundary
        val pitchIn = DoubleArray(totalLen)
        val yawIn = DoubleArray(totalLen)
        val rollIn = DoubleArray(totalLen)
        val timestamps = LongArray(totalLen)

        // Left padding: reflective
        for (i in 0 until padLen) {
            val srcIdx = padLen - i
            pitchIn[i] = rawAngles[srcIdx].pitch
            yawIn[i] = rawAngles[srcIdx].yaw
            rollIn[i] = rawAngles[srcIdx].roll
            timestamps[i] = rawAngles[srcIdx].timestampNs
        }
        // Center: original data
        for (i in 0 until n) {
            pitchIn[padLen + i] = rawAngles[i].pitch
            yawIn[padLen + i] = rawAngles[i].yaw
            rollIn[padLen + i] = rawAngles[i].roll
            timestamps[padLen + i] = rawAngles[i].timestampNs
        }
        // Right padding: reflective
        for (i in 0 until padLen) {
            val srcIdx = n - 1 - i
            pitchIn[n + padLen + i] = rawAngles[srcIdx].pitch
            yawIn[n + padLen + i] = rawAngles[srcIdx].yaw
            rollIn[n + padLen + i] = rawAngles[srcIdx].roll
            timestamps[n + padLen + i] = rawAngles[srcIdx].timestampNs
        }

        // Stronger tau values for post-stabilization (zero phase lag, smoother trajectory)
        // These are pure gyroscope tau values — no gravity fusion, no horizon lock
        val tauPitchYawPost = 0.65f  // Stronger than real-time 0.55s
        val tauRollPost = 0.75f      // Stronger than real-time 0.65s

        val pitchForward = DoubleArray(totalLen)
        val yawForward = DoubleArray(totalLen)
        val rollForward = DoubleArray(totalLen)

        // Forward pass
        pitchForward[0] = pitchIn[0]
        yawForward[0] = yawIn[0]
        rollForward[0] = rollIn[0]

        for (i in 1 until totalLen) {
            val dt = (timestamps[i] - timestamps[i - 1]) * 1e-9
            val alphaP = 1.0 - exp(-dt / tauPitchYawPost)
            val alphaY = 1.0 - exp(-dt / tauPitchYawPost)
            val alphaR = 1.0 - exp(-dt / tauRollPost)

            pitchForward[i] = pitchForward[i - 1] + (pitchIn[i] - pitchForward[i - 1]) * alphaP
            yawForward[i] = yawForward[i - 1] + (yawIn[i] - yawForward[i - 1]) * alphaY
            rollForward[i] = rollForward[i - 1] + (rollIn[i] - rollForward[i - 1]) * alphaR
        }

        // Backward pass
        val pitchSmooth = DoubleArray(totalLen)
        val yawSmooth = DoubleArray(totalLen)
        val rollSmooth = DoubleArray(totalLen)

        pitchSmooth[totalLen - 1] = pitchForward[totalLen - 1]
        yawSmooth[totalLen - 1] = yawForward[totalLen - 1]
        rollSmooth[totalLen - 1] = rollForward[totalLen - 1]

        for (i in (totalLen - 2) downTo 0) {
            val dt = (timestamps[i + 1] - timestamps[i]) * 1e-9
            val alphaP = 1.0 - exp(-dt / tauPitchYawPost)
            val alphaY = 1.0 - exp(-dt / tauPitchYawPost)
            val alphaR = 1.0 - exp(-dt / tauRollPost)

            pitchSmooth[i] = pitchSmooth[i + 1] + (pitchForward[i] - pitchSmooth[i + 1]) * alphaP
            yawSmooth[i] = yawSmooth[i + 1] + (yawForward[i] - yawSmooth[i + 1]) * alphaY
            rollSmooth[i] = rollSmooth[i + 1] + (rollForward[i] - rollSmooth[i + 1]) * alphaR
        }

        // Extract center portion (unpad) and convert back to list
        return (0 until n).map { i ->
            FrameAngles(
                timestamps[padLen + i],
                pitchSmooth[padLen + i],
                yawSmooth[padLen + i],
                rollSmooth[padLen + i]
            )
        }
    }

    /**
     * Computes per-frame stabilization correction: smooth - raw
     * Applies roll sign flip, roll clamping with tanh soft-knee, and 4-corner black-edge guard.
     * Matches SmoothGlRenderer.kt's exact geometric 4-corner guard for cropScale = 1.375f.
     */
    private fun computeCorrections(
        rawAngles: List<FrameAngles>,
        smoothAngles: List<FrameAngles>
    ): List<FrameCorrection> {
        val corrections = mutableListOf<FrameCorrection>()

        // Action Mode constants matching SmoothGlRenderer.kt
        val CROP_SCALE = 1.375f  // 22mm / 16mm
        val BLACK_EDGE_MARGIN = SmoothGlRenderer.SAFE_EDGE_LIMIT
        val ASPECT_RATIO = 9.0f / 16.0f  // portrait 9:16
        val MAX_ROLL_RAD = 0.2138f  // ~12.25°, geometric limit for 1.375x crop at 9:16

        for (i in rawAngles.indices) {
            val raw = rawAngles[i]
            val smooth = smoothAngles[i]

            // Correction = smoothed - raw (opposite of camera motion)
            var corrPitch = smooth.pitch - raw.pitch
            var corrYaw = smooth.yaw - raw.yaw
            var corrRoll = smooth.roll - raw.roll

            // Apply roll sign flip
            if (rollSignFlip) {
                corrRoll = -corrRoll
            }

            // Roll clamping with tanh soft-knee (matching SmoothGlRenderer.kt's LIMITER_V2_ROLL_L)
            // Soft-knee: linear below k=0.75*MAX, then tanh saturation
            val rollKnee = 0.75f * MAX_ROLL_RAD
            var corrRollClamped: Float
            if (abs(corrRoll) <= rollKnee) {
                corrRollClamped = corrRoll.toFloat()
            } else {
                val sign = if (corrRoll >= 0) 1.0 else -1.0
                corrRollClamped = (sign * (rollKnee + tanh(abs(corrRoll) - rollKnee))).toFloat()
            }
            corrRollClamped = corrRollClamped.coerceIn(-MAX_ROLL_RAD, MAX_ROLL_RAD)

            // Convert to NDC shift (matching SmoothGlRenderer.kt signs)
            val shiftX = (-CROP_SCALE * tan(corrYaw) / tan(halfFovX)).toFloat()
            val shiftY = (CROP_SCALE * tan(corrPitch) / tan(halfFovY)).toFloat()

            // Apply 4-corner black-edge guard scale (exact geometric, matching SmoothGlRenderer.kt)
            // blackEdgeGuardScale computes the max k ∈ [0,1] such that inverse-rotated screen corners
            // stay inside the crop-scaled frame: max(|u|, |v|) <= SAFE_EDGE_LIMIT (0.985f)
            val rollRad = Math.toRadians(corrRollClamped.toDouble()).toFloat()
            val guardScaleK = blackEdgeGuardScale(rollRad, shiftX, shiftY, CROP_SCALE)

            val finalShiftX = (shiftX * guardScaleK).toFloat()
            val finalShiftY = (shiftY * guardScaleK).toFloat()
            val finalRollDeg = Math.toDegrees(corrRollClamped.toDouble()).toFloat()

            corrections.add(FrameCorrection(
                timestampNs = raw.timestampNs,
                shiftX = finalShiftX,
                shiftY = finalShiftY,
                rollDeg = finalRollDeg,
                gain = guardScaleK
            ))
        }

        return corrections
    }

    /**
     * 4-corner black-edge guard scale (exact geometric, matching SmoothGlRenderer.kt).
     * Computes the max scale factor k ∈ [0,1] such that inverse-rotated screen corners
     * stay inside the crop-scaled frame: max(|u|, |v|) <= SAFE_EDGE_LIMIT (0.985f).
     *
     * For portrait 9:16 with sensorOrientation=90, the inverse transform is:
     *   u = (c + s/a) + c*|tx| + (s/a)*|ty|
     *   v = (c + a*s) + a*s*|tx| + c*|ty|
     * where a = width/height = 9/16, c = cos(roll), s = |sin(roll)|, s/a = s/a.
     */
    private fun blackEdgeGuardScale(thetaRad: Float, tx: Float, ty: Float, crop: Float): Float {
        val a = ASPECT_RATIO  // 9/16 for portrait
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
     * Applies rolling shutter shear across 10 strips per frame.
     * Uses linear shear only (dRollRs = 0f) to avoid water-ripple artifacts.
     */
    private fun applyRollingShutterShear(
        corrections: List<FrameCorrection>,
        frameTimestampsNs: List<Long>
    ): List<FrameStripCorrections> {
        val EIS_ROW_STRIPS = 10
        val stripCorrectionsList = mutableListOf<FrameStripCorrections>()

        for (i in corrections.indices) {
            val corr = corrections[i]
            val frameTs = frameTimestampsNs[i]
            val skewNs = rollingShutterSkewNs

            val strips = mutableListOf<StripCorrection>()
            for (k in 0..EIS_ROW_STRIPS) {
                val fraction = -0.5 + k.toDouble() / EIS_ROW_STRIPS
                val offsetNs = (fraction * skewNs * ultraRsFactor).toLong()
                val stripTs = (frameTs + offsetNs).coerceAtLeast(0L)

                // Linear shear: dAngle = omega * (fraction * effectiveSkewSec)
                // We approximate by scaling the correction by fraction
                // (since correction is proportional to angle, and angle = omega * time)
                val stripShiftX = (corr.shiftX * fraction).toFloat()
                val stripShiftY = (corr.shiftY * fraction).toFloat()
                val stripRollDeg = (corr.rollDeg * fraction).toFloat()

                strips.add(StripCorrection(
                    stripTs = stripTs,
                    shiftX = stripShiftX,
                    shiftY = stripShiftY,
                    rollDeg = stripRollDeg
                ))
            }

            stripCorrectionsList.add(FrameStripCorrections(corr.timestampNs, strips))
        }

        return stripCorrectionsList
    }

    /**
     * Re-renders the raw video with stabilization using OpenGL offscreen.
     * Returns path to stabilized video file.
     * Uses decode -> OpenGL render -> encode pipeline.
     */
    private fun reRenderVideo(
        rawVideoPath: String,
        stripCorrections: List<FrameStripCorrections>,
        frameTimestampsNs: List<Long>,
        progressCallback: ProgressCallback
    ): String? {
        // Extract video dimensions and create output file
        val extractor = MediaExtractor()
        extractor.setDataSource(rawVideoPath)

        var videoTrack = -1
        for (i in 0 until extractor.trackCount) {
            val format = extractor.getTrackFormat(i)
            val mime = format.getString(MediaFormat.KEY_MIME) ?: ""
            if (mime.startsWith("video/")) {
                videoTrack = i
                break
            }
        }

        if (videoTrack == -1) {
            throw IllegalStateException("No video track found")
        }

        extractor.selectTrack(videoTrack)
        val videoFormat = extractor.getTrackFormat(videoTrack)
        val width = videoFormat.getInteger(MediaFormat.KEY_WIDTH)
        val height = videoFormat.getInteger(MediaFormat.KEY_HEIGHT)

        // Align to 16-pixel multiples for encoder
        val encWidth = (width + 15) / 16 * 16
        val encHeight = (height + 15) / 16 * 16

        // Create MediaStore entry with IS_PENDING=1 for the stabilized video
        val timestamp = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
        val fileName = "VID_ACTION_${timestamp}.mp4"

        val resolver = context.contentResolver
        val values = ContentValues().apply {
            put(MediaStore.Video.Media.DISPLAY_NAME, fileName)
            put(MediaStore.Video.Media.MIME_TYPE, "video/mp4")
            put(MediaStore.Video.Media.RELATIVE_PATH, Environment.DIRECTORY_DCIM + "/Camera")
            put(MediaStore.Video.Media.IS_PENDING, 1)
        }

        val uri = resolver.insert(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, values)
            ?: throw IllegalStateException("Failed to insert MediaStore record")

        val pfd = resolver.openFileDescriptor(uri, "rw")
            ?: throw IllegalStateException("Failed to open FileDescriptor for $uri")

        // Configure encoder
        val encoder = MediaCodec.createEncoderByType(MediaFormat.MIMETYPE_VIDEO_AVC)
        val encoderFormat = MediaFormat.createVideoFormat(MediaFormat.MIMETYPE_VIDEO_AVC, encWidth, encHeight).apply {
            setInteger(MediaFormat.KEY_COLOR_FORMAT, MediaCodecInfo.CodecCapabilities.COLOR_FormatSurface)
            setInteger(MediaFormat.KEY_BIT_RATE, 20_000_000)
            setInteger(MediaFormat.KEY_FRAME_RATE, 30)
            setInteger(MediaFormat.KEY_I_FRAME_INTERVAL, 1)
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                setInteger(MediaFormat.KEY_MAX_B_FRAMES, 0)
            }
        }
        encoder.configure(encoderFormat, null, null, MediaCodec.CONFIGURE_FLAG_ENCODE)
        val encoderSurface = encoder.createInputSurface()
        encoder.start()

        // Create EGL surface for encoder input surface (needed for OpenGL rendering)
        val eglEncoderSurface = EGL14.eglCreateWindowSurface(
            eglDisplay,
            eglConfig!!,
            encoderSurface,
            intArrayOf(EGL14.EGL_NONE),
            0
        )
        if (eglEncoderSurface == EGL14.EGL_NO_SURFACE) {
            throw RuntimeException("eglCreateWindowSurface failed: 0x${Integer.toHexString(EGL14.eglGetError())}")
        }

        // Create muxer using ParcelFileDescriptor from MediaStore
        val muxer = MediaMuxer(pfd.fileDescriptor, MediaMuxer.OutputFormat.MUXER_OUTPUT_MPEG_4)
        muxer.setOrientationHint(90)
        var videoTrackIndex = -1
        var muxerStarted = false

        // Configure decoder - output to SurfaceTexture for OpenGL rendering
        val mimeType = videoFormat.getString(MediaFormat.KEY_MIME) ?: "video/avc"
        val decoder = MediaCodec.createDecoderByType(mimeType)
        val decoderSurface = Surface(renderer!!.getInputSurfaceTexture()!!)
        decoder.configure(videoFormat, decoderSurface, null, 0)
        decoder.start()

        val bufferInfo = MediaCodec.BufferInfo()
        var frameIndex = 0
        var sawEOS = false

        try {
            // Set up renderer with first frame
            renderer?.setMvpMatrix(buildMvpMatrix(width, height, encWidth, encHeight))
            renderer?.setStripCorrections(stripCorrections[0].strips)

            while (!sawEOS) {
                // Decode
                val inputIndex = decoder.dequeueInputBuffer(10000)
                if (inputIndex >= 0) {
                    val buffer = decoder.getInputBuffer(inputIndex)!!
                    val sampleSize = extractor.readSampleData(buffer, 0)
                    if (sampleSize < 0) {
                        decoder.queueInputBuffer(inputIndex, 0, 0, 0, MediaCodec.BUFFER_FLAG_END_OF_STREAM)
                        sawEOS = true
                    } else {
                        val pts = extractor.sampleTime
                        decoder.queueInputBuffer(inputIndex, 0, sampleSize, pts, 0)
                        extractor.advance()
                    }
                }

                // Get decoded frame - rendered to SurfaceTexture
                val outputIndex = decoder.dequeueOutputBuffer(bufferInfo, 10000)
                when (outputIndex) {
                    MediaCodec.INFO_OUTPUT_FORMAT_CHANGED -> {
                        // Format changed, no-op for decoder
                    }
                    MediaCodec.INFO_OUTPUT_BUFFERS_CHANGED -> {}
                    MediaCodec.INFO_TRY_AGAIN_LATER -> {}
                    else -> {
                        if (outputIndex >= 0) {
                            // Release decoder buffer to SurfaceTexture
                            decoder.releaseOutputBuffer(outputIndex, true)

                            // Render stabilization for this frame to encoder surface
                            if (frameIndex < stripCorrections.size) {
                                renderer?.setMvpMatrix(buildMvpMatrix(width, height, encWidth, encHeight))
                                renderer?.setStripCorrections(stripCorrections[frameIndex].strips)

                                // Render frame to encoder surface
                                val success = renderer?.drawFrame(eglEncoderSurface, bufferInfo.presentationTimeUs * 1000L)
                                if (success != true) {
                                    Log.w(TAG, "Failed to render frame $frameIndex")
                                }
                                frameIndex++
                            }

                            // Get encoded frame from encoder
                            while (true) {
                                val encIndex = encoder.dequeueOutputBuffer(bufferInfo, 10000)
                                when (encIndex) {
                                    MediaCodec.INFO_OUTPUT_FORMAT_CHANGED -> {
                                        val encFormat = encoder.outputFormat
                                        videoTrackIndex = muxer.addTrack(encFormat)
                                        muxer.start()
                                        muxerStarted = true
                                    }
                                    MediaCodec.INFO_TRY_AGAIN_LATER -> break
                                    else -> {
                                        if (encIndex >= 0) {
                                            val encBuffer = encoder.getOutputBuffer(encIndex)!!
                                            if ((bufferInfo.flags and MediaCodec.BUFFER_FLAG_CODEC_CONFIG) != 0) {
                                                bufferInfo.size = 0
                                            }
                                            if (bufferInfo.size > 0 && muxerStarted) {
                                                muxer.writeSampleData(videoTrackIndex, encBuffer, bufferInfo)
                                            }
                                            encoder.releaseOutputBuffer(encIndex, false)
                                            if ((bufferInfo.flags and MediaCodec.BUFFER_FLAG_END_OF_STREAM) != 0) {
                                                sawEOS = true
                                                break
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                // Update progress
                val progress = frameIndex.toDouble() / stripCorrections.size
                progressCallback.onProgress(
                    (0.75f + progress * 0.2f).toFloat(),
                    "Mere-render: ${(progress * 100).toInt()}%"
                )
            }

            // Signal EOS to encoder
            encoder.signalEndOfInputStream()
            while (true) {
                val encIndex = encoder.dequeueOutputBuffer(bufferInfo, 10000)
                if (encIndex == MediaCodec.INFO_TRY_AGAIN_LATER) break
                if (encIndex >= 0) {
                    val encBuffer = encoder.getOutputBuffer(encIndex)!!
                    if (bufferInfo.size > 0 && muxerStarted) {
                        muxer.writeSampleData(videoTrackIndex, encBuffer, bufferInfo)
                    }
                    encoder.releaseOutputBuffer(encIndex, false)
                    if ((bufferInfo.flags and MediaCodec.BUFFER_FLAG_END_OF_STREAM) != 0) {
                        break
                    }
                }
            }

            muxer.stop()

            // Update MediaStore entry: IS_PENDING = 0
            val values = ContentValues().apply {
                put(MediaStore.Video.Media.IS_PENDING, 0)
            }
            resolver.update(uri, values, null, null)

            return uri.toString()

        } finally {
            encoder.stop()
            encoder.release()
            decoder.stop()
            decoder.release()
            decoderSurface.release()
            if (eglEncoderSurface != EGL14.EGL_NO_SURFACE) {
                EGL14.eglDestroySurface(eglDisplay, eglEncoderSurface)
            }
            extractor.release()
            muxer.release()
            try { pfd.close() } catch (_: Exception) {}
        }
    }

    private fun buildMvpMatrix(srcW: Int, srcH: Int, dstW: Int, dstH: Int): FloatArray {
        val mvp = FloatArray(16)
        Matrix.setIdentityM(mvp, 0)
        // Fit src into dst with letterboxing, then rotate 90° for portrait encoder
        val scaleX = dstW.toFloat() / srcW
        val scaleY = dstH.toFloat() / srcH
        val scale = min(scaleX, scaleY)
        Matrix.scaleM(mvp, 0, scale, scale, 1.0f)
        Matrix.rotateM(mvp, 0, 90f, 0f, 0f, 1f)
        return mvp
    }

    // Data classes
    private data class GyroAngleSample(
        val timestampNs: Long,
        val pitch: Double,
        val yaw: Double,
        val roll: Double
    )

    private data class FrameAngles(
        val timestampNs: Long,
        val pitch: Double,
        val yaw: Double,
        val roll: Double
    )

    private data class FrameCorrection(
        val timestampNs: Long,
        val shiftX: Float,
        val shiftY: Float,
        val rollDeg: Float,
        val gain: Float
    )

    private data class StripCorrection(
        val stripTs: Long,
        val shiftX: Float,
        val shiftY: Float,
        val rollDeg: Float
    )

    private data class FrameStripCorrections(
        val frameTimestampNs: Long,
        val strips: List<StripCorrection>
    )

    /**
     * Offscreen renderer for post-stabilization frame re-rendering.
     * Uses 10 horizontal strips with per-strip MVP matrices (vertex shader) —
     * matching SmoothGlRenderer.kt's proven T * S⁻¹ * R * S * Crop matrix order.
     * Strips are horizontal (x-axis) to match sensorOrientation=90 portrait readout.
     */
    private class PostStabilizerRenderer(
        private val cropScale: Float,
        private val halfFovX: Float,
        private val halfFovY: Float,
        private val sensorOrientation: Int,
        private val displayRotation: Int,
        private val rollingShutterSkewNs: Long,
        private val ultraRsFactor: Float,
        private val rollSignFlip: Boolean,
        private val blackEdgeMargin: Float
    ) {

        private var programId = 0
        private var texInput = 0
        private var aPositionHandle = 0
        private var aTexCoordHandle = 0
        private var aSourcePosHandle = 0
        private var uMvpMatrixHandle = 0
        private var uTexMatrixHandle = 0
        private var uTexHandle = 0
        private var uCropScaleHandle = 0
        private var uStripMatrixHandle: IntArray? = null  // per-strip MVP matrices
        private var uNumStripsHandle = 0

        private val stMatrix = FloatArray(16)
        private val mvpMatrix = FloatArray(16)
        private val vertexBuffer: FloatBuffer = ByteBuffer.allocateDirect(11 * 2 * 2 * 4).order(ByteOrder.nativeOrder()).asFloatBuffer()
        private val transformedVertexBuffer: FloatBuffer = ByteBuffer.allocateDirect(11 * 2 * 2 * 4).order(ByteOrder.nativeOrder()).asFloatBuffer()
        private val texCoordBuffer: FloatBuffer = ByteBuffer.allocateDirect(11 * 2 * 2 * 4).order(ByteOrder.nativeOrder()).asFloatBuffer()
        private val rowCombinedMatrix = FloatArray(16)
        private val rowPointIn = floatArrayOf(0f, 0f, 0f, 1f)
        private val rowPointOut = FloatArray(4)

        private var currentStrips: List<StripCorrection> = emptyList()
        private var inputSurfaceTexture: android.graphics.SurfaceTexture? = null
        private var eglDisplay: AndroidEGLDisplay = EGL14.EGL_NO_DISPLAY
        private var eglContext: AndroidEGLContext = EGL14.EGL_NO_CONTEXT

        // EIS constants matching SmoothGlRenderer.kt
        private val EIS_ROW_STRIPS = 10
        private val EIS_ROW_MATRIX_COUNT = 11
        private val CROP_SCALE = 1.375f

        init {
            buildRowMesh()
            buildTexCoords()
        }

        private fun buildRowMesh() {
            // 10 horizontal strips = 11 boundaries spanning x = +1.0 to -1.0
            // sensorOrientation = 90 (portrait) -> vertical readout -> horizontal strips
            // right (+1) to left (-1) to match sensor readout direction
            vertexBuffer.clear()
            for (i in 0..EIS_ROW_STRIPS) {
                val x = 1.0f - 2.0f * i.toFloat() / EIS_ROW_STRIPS.toFloat()  // right -> left
                val u = (x + 1.0f) * 0.5f
                vertexBuffer.put(x); vertexBuffer.put(-1.0f)
                vertexBuffer.put(x); vertexBuffer.put(1.0f)
            }
            vertexBuffer.position(0)
        }

        private fun buildTexCoords() {
            // TexCoords match vertex positions in NDC [-1,1] -> UV [0,1]
            texCoordBuffer.clear()
            for (i in 0..EIS_ROW_STRIPS) {
                val u = 1.0f - i.toFloat() / EIS_ROW_STRIPS.toFloat()
                texCoordBuffer.put(u); texCoordBuffer.put(0.0f)
                texCoordBuffer.put(u); texCoordBuffer.put(1.0f)
            }
            texCoordBuffer.position(0)
        }

        private fun buildRowTransformedVertices(mvp: FloatArray, strips: List<StripCorrection>) {
            // Build per-strip transformed clip-space vertices
            // Each strip boundary uses its own EIS matrix
            transformedVertexBuffer.position(0)
            vertexBuffer.position(0)

            for (i in 0 until EIS_ROW_MATRIX_COUNT) {
                // Build EIS matrix for this strip boundary
                val strip = strips[i]
                val rollRad = Math.toRadians(strip.rollDeg.toDouble()).toFloat()

                // Build EIS matrix matching SmoothGlRenderer.kt: T * S⁻¹ * R * S * Crop
                val eisMatrix = FloatArray(16)
                Matrix.setIdentityM(eisMatrix, 0)

                // 1. Translate in NDC (counter-motion) — outermost
                Matrix.translateM(eisMatrix, 0, strip.shiftX, strip.shiftY, 0f)

                val aspect = 1.0f  // We're rendering to square encoder surface, aspect handled by MVP
                // 2. NDC → square physical space: X *= 1/aspect (S⁻¹)
                Matrix.scaleM(eisMatrix, 0, 1f / aspect, 1f, 1f)
                // 3. Rotate around Z in square space
                Matrix.rotateM(eisMatrix, 0, strip.rollDeg, 0f, 0f, 1f)
                // 4. Square → NDC: X *= aspect (S)
                Matrix.scaleM(eisMatrix, 0, aspect, 1f, 1f)
                // 5. Crop scale — innermost
                Matrix.scaleM(eisMatrix, 0, CROP_SCALE, CROP_SCALE, 1f)

                // Combine with MVP
                Matrix.multiplyMM(rowCombinedMatrix, 0, mvpMatrix, 0, eisMatrix, 0)

                // Transform the two boundary vertices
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

        fun setStripCorrections(strips: List<StripCorrection>) {
            // Pre-compute transformed vertices for current MVP
            if (strips.size >= EIS_ROW_MATRIX_COUNT) {
                buildRowTransformedVertices(mvpMatrix, strips)
            }
            currentStrips = strips
        }

        fun setMvpMatrix(mvp: FloatArray) {
            System.arraycopy(mvp, 0, mvpMatrix, 0, 16)
        }

        fun getInputSurfaceTexture(): android.graphics.SurfaceTexture? = inputSurfaceTexture

        fun setInputSurfaceTexture(st: android.graphics.SurfaceTexture) {
            inputSurfaceTexture = st
        }

        fun initGL(eglDisplay: AndroidEGLDisplay, eglContext: AndroidEGLContext) {
            this.eglDisplay = eglDisplay
            this.eglContext = eglContext

            GLES20.glClearColor(0f, 0f, 0f, 1f)

            programId = createProgram(VERTEX_SHADER, FRAGMENT_SHADER)
            aPositionHandle = GLES20.glGetAttribLocation(programId, "aPosition")
            aSourcePosHandle = GLES20.glGetAttribLocation(programId, "aSourcePos")
            aTexCoordHandle = GLES20.glGetAttribLocation(programId, "aTexCoord")
            uMvpMatrixHandle = GLES20.glGetUniformLocation(programId, "uMvpMatrix")
            uTexMatrixHandle = GLES20.glGetUniformLocation(programId, "uTexMatrix")
            uTexHandle = GLES20.glGetUniformLocation(programId, "uTex")
            uCropScaleHandle = GLES20.glGetUniformLocation(programId, "uCropScale")
            uStripMatrixHandle = IntArray(EIS_ROW_MATRIX_COUNT) { GLES20.glGetUniformLocation(programId, "uStripMatrix[$it]") }
            uNumStripsHandle = GLES20.glGetUniformLocation(programId, "uNumStrips")

            // Create input texture
            val textures = IntArray(1)
            GLES20.glGenTextures(1, textures, 0)
            texInput = textures[0]
            GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, texInput)
            GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_MIN_FILTER, GLES20.GL_LINEAR)
            GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_MAG_FILTER, GLES20.GL_LINEAR)
            GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_WRAP_S, GLES20.GL_CLAMP_TO_EDGE)
            GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_WRAP_T, GLES20.GL_CLAMP_TO_EDGE)
            GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, 0)

            // Create surface texture for decoder input
            inputSurfaceTexture = android.graphics.SurfaceTexture(texInput)
            inputSurfaceTexture?.setOnFrameAvailableListener { _ -> }
        }

        fun drawFrame(encoderSurface: EGLSurface, ptsNs: Long): Boolean {
            if (!EGL14.eglMakeCurrent(eglDisplay, encoderSurface, encoderSurface, eglContext)) {
                return false
            }

            inputSurfaceTexture?.updateTexImage()
            inputSurfaceTexture?.getTransformMatrix(stMatrix)

            GLES20.glClear(GLES20.GL_COLOR_BUFFER_BIT)
            GLES20.glUseProgram(programId)

            GLES20.glActiveTexture(GLES20.GL_TEXTURE0)
            GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, texInput)
            GLES20.glUniform1i(uTexHandle, 0)
            GLES20.glUniformMatrix4fv(uTexMatrixHandle, 1, false, stMatrix, 0)
            GLES20.glUniform1f(uCropScaleHandle, CROP_SCALE)
            GLES20.glUniform1i(uNumStripsHandle, EIS_ROW_STRIPS + 1)

            // Bind per-strip MVP matrices
            for (i in 0 until EIS_ROW_MATRIX_COUNT) {
                val stripMatrix = getStripMatrix(i)
                GLES20.glUniformMatrix4fv(uStripMatrixHandle!![i], 1, false, stripMatrix, 0)
            }

            // Bind attributes
            transformedVertexBuffer.position(0)
            GLES20.glEnableVertexAttribArray(aPositionHandle)
            GLES20.glVertexAttribPointer(aPositionHandle, 2, GLES20.GL_FLOAT, false, 0, transformedVertexBuffer)

            vertexBuffer.position(0)
            GLES20.glEnableVertexAttribArray(aSourcePosHandle)
            GLES20.glVertexAttribPointer(aSourcePosHandle, 2, GLES20.GL_FLOAT, false, 0, vertexBuffer)

            texCoordBuffer.position(0)
            GLES20.glEnableVertexAttribArray(aTexCoordHandle)
            GLES20.glVertexAttribPointer(aTexCoordHandle, 2, GLES20.GL_FLOAT, false, 0, texCoordBuffer)

            GLES20.glDrawArrays(GLES20.GL_TRIANGLE_STRIP, 0, EIS_ROW_MATRIX_COUNT * 2)

            GLES20.glDisableVertexAttribArray(aPositionHandle)
            GLES20.glDisableVertexAttribArray(aSourcePosHandle)
            GLES20.glDisableVertexAttribArray(aTexCoordHandle)

            EGLExt.eglPresentationTimeANDROID(eglDisplay, encoderSurface, ptsNs)
            EGL14.eglSwapBuffers(eglDisplay, encoderSurface)

            return true
        }

        private fun getStripMatrix(stripIdx: Int): FloatArray {
            // Rebuild matrix on demand (could cache for performance)
            val strip = currentStrips[stripIdx]

            val eisMatrix = FloatArray(16)
            Matrix.setIdentityM(eisMatrix, 0)

            // SmoothGlRenderer.kt exact matrix order: T * S⁻¹ * R * S * Crop
            // 1. Translate in NDC (counter-motion) — outermost
            Matrix.translateM(eisMatrix, 0, strip.shiftX, strip.shiftY, 0f)

            val aspect = 1.0f
            // 2. NDC → square physical space: X *= 1/aspect (S⁻¹)
            Matrix.scaleM(eisMatrix, 0, 1f / aspect, 1f, 1f)
            // 3. Rotate around Z in square space
            Matrix.rotateM(eisMatrix, 0, strip.rollDeg, 0f, 0f, 1f)
            // 4. Square → NDC: X *= aspect (S)
            Matrix.scaleM(eisMatrix, 0, aspect, 1f, 1f)
            // 5. Crop scale — innermost
            Matrix.scaleM(eisMatrix, 0, CROP_SCALE, CROP_SCALE, 1f)

            // Combine with MVP
            val combined = FloatArray(16)
            Matrix.multiplyMM(combined, 0, mvpMatrix, 0, eisMatrix, 0)
            return combined
        }

        fun release() {
            if (programId != 0) {
                GLES20.glDeleteProgram(programId)
                programId = 0
            }
            if (texInput != 0) {
                GLES20.glDeleteTextures(1, intArrayOf(texInput), 0)
                texInput = 0
            }
            inputSurfaceTexture?.release()
            inputSurfaceTexture = null
        }

        companion object {
            private const val VERTEX_SHADER = """
                uniform mat4 uMvpMatrix;
                uniform mat4 uTexMatrix;
                uniform samplerExternalOES uTex;
                uniform float uCropScale;
                uniform int uNumStrips;
                uniform mat4 uStripMatrix[11];
                attribute vec2 aPosition;
                attribute vec2 aSourcePos;
                attribute vec2 aTexCoord;
                varying vec2 vTexCoord;

                void main() {
                    // Transform position by per-strip EIS matrix
                    int stripIdx = int(aSourcePos.x * 10.0 + 0.5);  // 0..10 from sourcePos.x
                    stripIdx = min(stripIdx, uNumStrips - 1);
                    gl_Position = uStripMatrix[stripIdx] * vec4(aPosition, 0.0, 1.0);

                    // TexCoord passes through uTexMatrix for external texture
                    vTexCoord = (uTexMatrix * vec4(aTexCoord, 0.0, 1.0)).xy;
                }
            """

            private const val FRAGMENT_SHADER = """
                #extension GL_OES_EGL_image_external : require
                precision mediump float;
                uniform samplerExternalOES uTex;
                uniform float uCropScale;
                uniform int uNumStrips;
                varying vec2 vTexCoord;

                void main() {
                    // Crop-scale mapping in texture space
                    vec2 finalUv = (vTexCoord - 0.5) / uCropScale + 0.5;

                    // Black edge protection
                    if (finalUv.x < 0.0 || finalUv.x > 1.0 || finalUv.y < 0.0 || finalUv.y > 1.0) {
                        gl_FragColor = vec4(0.0, 0.0, 0.0, 1.0);
                    } else {
                        gl_FragColor = texture2D(uTex, finalUv);
                    }
                }
            """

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
        }
    }
}
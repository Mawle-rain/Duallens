package com.fynixar.smoothdualcam

import android.Manifest
import android.content.ContentValues
import android.content.Context
import android.content.pm.PackageManager
import android.media.AudioFormat
import android.media.AudioRecord
import android.media.MediaCodec
import android.media.MediaCodecInfo
import android.media.MediaFormat
import android.media.MediaMuxer
import android.media.MediaRecorder
import android.media.MediaScannerConnection
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Environment
import android.os.ParcelFileDescriptor
import android.os.Process
import android.provider.MediaStore
import android.util.Log
import android.view.Surface
import androidx.core.content.ContextCompat
import java.io.File
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import java.util.concurrent.atomic.AtomicBoolean

class VideoRecorder(private val context: Context) {

    private var videoEncoder: MediaCodec? = null
    private var audioEncoder: MediaCodec? = null
    private var audioRecord: AudioRecord? = null
    private var mediaMuxer: MediaMuxer? = null

    private var outputUri: Uri? = null
    private var outputPfd: ParcelFileDescriptor? = null
    private var legacyOutputFile: File? = null
    private var isTempFileRecording = false
    private var tempFilePath: String? = null

    private var videoTrackIndex = -1
    private var audioTrackIndex = -1
    private var muxerStarted = false

    private val muxerLock = Any()
    private val isRecordingFlag = AtomicBoolean(false)

    private var videoDrainThread: Thread? = null
    private var audioThread: Thread? = null

    var inputSurface: Surface? = null
        private set

    var recordingStartTimeNs: Long = 0L
        private set

    val isRecording: Boolean
        get() = isRecordingFlag.get()

    fun start(
        width: Int = VIDEO_WIDTH,
        height: Int = VIDEO_HEIGHT,
        fps: Int = VIDEO_FPS,
        outputFilePath: String? = null  // null = MediaStore, non-null = temp file path
    ): Surface? {
        if (isRecordingFlag.get()) return inputSurface

        if (ContextCompat.checkSelfPermission(context, Manifest.permission.RECORD_AUDIO)
            != PackageManager.PERMISSION_GRANTED
        ) {
            Log.e(TAG, "RECORD_AUDIO permission missing")
            return null
        }

        return try {
            videoTrackIndex = -1
            audioTrackIndex = -1
            muxerStarted = false
            isTempFileRecording = outputFilePath != null
            tempFilePath = outputFilePath

            val muxer = if (outputFilePath != null) {
                MediaMuxer(outputFilePath, MediaMuxer.OutputFormat.MUXER_OUTPUT_MPEG_4)
            } else {
                createMediaMuxer()
            }
            mediaMuxer = muxer
            if (isTempFileRecording) {
                muxer.setOrientationHint(90)
            }

            val videoBitrate = if (width >= 1920 || height >= 1920) {
                VIDEO_BITRATE_1080P
            } else {
                VIDEO_BITRATE_720P
            }

            // H.264 AVC with Surface input and zero B-frames to minimize encoder frame retention
            val videoFormat = MediaFormat.createVideoFormat(
                MediaFormat.MIMETYPE_VIDEO_AVC,
                width,
                height
            ).apply {
                setInteger(
                    MediaFormat.KEY_COLOR_FORMAT,
                    MediaCodecInfo.CodecCapabilities.COLOR_FormatSurface
                )
                setInteger(MediaFormat.KEY_BIT_RATE, videoBitrate)
                setInteger(MediaFormat.KEY_FRAME_RATE, fps)
                setInteger(MediaFormat.KEY_I_FRAME_INTERVAL, VIDEO_I_FRAME_INTERVAL)
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                    setInteger(MediaFormat.KEY_MAX_B_FRAMES, 0)
                }
            }

            val vCodec = MediaCodec.createEncoderByType(MediaFormat.MIMETYPE_VIDEO_AVC).apply {
                configure(videoFormat, null, null, MediaCodec.CONFIGURE_FLAG_ENCODE)
            }
            val surface = vCodec.createInputSurface()
            vCodec.start()
            videoEncoder = vCodec
            inputSurface = surface

            // AAC Audio (44100 Hz, Mono)
            val minBufferSize = AudioRecord.getMinBufferSize(
                AUDIO_SAMPLE_RATE,
                AUDIO_CHANNEL_CONFIG,
                AUDIO_FORMAT
            ).coerceAtLeast(AUDIO_MIN_BUFFER_BYTES)

            val audioRec = AudioRecord(
                MediaRecorder.AudioSource.CAMCORDER,
                AUDIO_SAMPLE_RATE,
                AUDIO_CHANNEL_CONFIG,
                AUDIO_FORMAT,
                minBufferSize * 2
            )
            if (audioRec.state != AudioRecord.STATE_INITIALIZED) {
                throw IllegalStateException("AudioRecord initialization failed")
            }
            audioRecord = audioRec

            val audioFormat = MediaFormat.createAudioFormat(
                MediaFormat.MIMETYPE_AUDIO_AAC,
                AUDIO_SAMPLE_RATE,
                AUDIO_CHANNEL_COUNT
            ).apply {
                setInteger(
                    MediaFormat.KEY_AAC_PROFILE,
                    MediaCodecInfo.CodecProfileLevel.AACObjectLC
                )
                setInteger(MediaFormat.KEY_BIT_RATE, AUDIO_BITRATE)
                setInteger(MediaFormat.KEY_MAX_INPUT_SIZE, minBufferSize)
            }

            val aCodec = MediaCodec.createEncoderByType(MediaFormat.MIMETYPE_AUDIO_AAC).apply {
                configure(audioFormat, null, null, MediaCodec.CONFIGURE_FLAG_ENCODE)
                start()
            }
            audioEncoder = aCodec

            recordingStartTimeNs = System.nanoTime()
            isRecordingFlag.set(true)

            audioRec.startRecording()

            videoDrainThread = Thread({ drainVideoEncoder() }, "VideoDrainThread").apply { start() }
            audioThread = Thread({ recordAndDrainAudio(minBufferSize) }, "AudioRecordThread").apply {
                start()
            }

            surface
        } catch (e: Exception) {
            Log.e(TAG, "Failed to start VideoRecorder", e)
            cleanupOnError()
            null
        }
    }

    fun stop(): String? {
        if (!isRecordingFlag.compareAndSet(true, false)) {
            return null
        }

        try {
            videoEncoder?.signalEndOfInputStream()
        } catch (e: Exception) {
            Log.w(TAG, "signalEndOfInputStream failed", e)
        }

        try {
            audioRecord?.stop()
        } catch (e: Exception) {
            Log.w(TAG, "AudioRecord.stop failed", e)
        }

        joinThreadSafely(videoDrainThread)
        joinThreadSafely(audioThread)
        videoDrainThread = null
        audioThread = null

        val savedLocation = finalizeMuxerAndMediaStore()
        releaseCodecsAndResources()
        return savedLocation
    }

    private fun drainVideoEncoder() {
        Process.setThreadPriority(Process.THREAD_PRIORITY_DISPLAY)
        val codec = videoEncoder ?: return
        val bufferInfo = MediaCodec.BufferInfo()
        var stopIdleSpin = 0

        while (true) {
            val index = try {
                codec.dequeueOutputBuffer(bufferInfo, CODEC_TIMEOUT_US)
            } catch (e: Exception) {
                Log.w(TAG, "Video dequeueOutputBuffer error", e)
                break
            }

            when {
                index == MediaCodec.INFO_TRY_AGAIN_LATER -> {
                    if (!isRecordingFlag.get()) {
                        stopIdleSpin++
                        if (stopIdleSpin > MAX_EOS_WAIT_SPINS) {
                            Log.w(TAG, "Timed out waiting for video EOS")
                            break
                        }
                    }
                }
                index == MediaCodec.INFO_OUTPUT_FORMAT_CHANGED -> {
                    stopIdleSpin = 0
                    synchronized(muxerLock) {
                        val muxer = mediaMuxer
                        if (muxer != null && videoTrackIndex < 0) {
                            videoTrackIndex = muxer.addTrack(codec.outputFormat)
                            tryStartMuxerLocked()
                        }
                    }
                }
                index >= 0 -> {
                    stopIdleSpin = 0
                    val encodedData = codec.getOutputBuffer(index)
                    if (encodedData != null) {
                        if ((bufferInfo.flags and MediaCodec.BUFFER_FLAG_CODEC_CONFIG) != 0) {
                            bufferInfo.size = 0
                        }

                        if (bufferInfo.size > 0) {
                            synchronized(muxerLock) {
                                if (muxerStarted && videoTrackIndex >= 0) {
                                    encodedData.position(bufferInfo.offset)
                                    encodedData.limit(bufferInfo.offset + bufferInfo.size)
                                    mediaMuxer?.writeSampleData(videoTrackIndex, encodedData, bufferInfo)
                                }
                            }
                        }
                    }
                    codec.releaseOutputBuffer(index, false)

                    if ((bufferInfo.flags and MediaCodec.BUFFER_FLAG_END_OF_STREAM) != 0) {
                        break
                    }
                }
            }
        }
    }

    private fun recordAndDrainAudio(readBufferSize: Int) {
        Process.setThreadPriority(Process.THREAD_PRIORITY_URGENT_AUDIO)
        val codec = audioEncoder ?: return
        val recorder = audioRecord ?: return
        val pcmBuffer = ByteArray(readBufferSize)
        val bufferInfo = MediaCodec.BufferInfo()
        var eosSent = false
        var totalSamplesRead = 0L
        var audioBasePtsUs = -1L

        while (!eosSent || !drainAudioOutput(codec, bufferInfo)) {
            if (!eosSent) {
                val inputIndex = try {
                    codec.dequeueInputBuffer(CODEC_TIMEOUT_US)
                } catch (e: Exception) {
                    Log.w(TAG, "Audio dequeueInputBuffer error", e)
                    break
                }

                if (inputIndex >= 0) {
                    val inputBuffer = codec.getInputBuffer(inputIndex)
                    inputBuffer?.clear()

                    if (!isRecordingFlag.get()) {
                        val ptsUs = computeAudioPtsUs(audioBasePtsUs, totalSamplesRead)
                        codec.queueInputBuffer(
                            inputIndex,
                            0,
                            0,
                            ptsUs,
                            MediaCodec.BUFFER_FLAG_END_OF_STREAM
                        )
                        eosSent = true
                    } else {
                        val bytesRead = recorder.read(pcmBuffer, 0, pcmBuffer.size)
                        if (bytesRead > 0) {
                            if (audioBasePtsUs < 0L) {
                                audioBasePtsUs = ((System.nanoTime() - recordingStartTimeNs) / 1000L)
                                    .coerceAtLeast(0L)
                            }
                            val ptsUs = computeAudioPtsUs(audioBasePtsUs, totalSamplesRead)
                            totalSamplesRead += bytesRead / BYTES_PER_MONO_SAMPLE

                            inputBuffer?.put(pcmBuffer, 0, bytesRead)
                            codec.queueInputBuffer(inputIndex, 0, bytesRead, ptsUs, 0)
                        } else if (bytesRead < 0) {
                            val ptsUs = computeAudioPtsUs(audioBasePtsUs, totalSamplesRead)
                            codec.queueInputBuffer(
                                inputIndex,
                                0,
                                0,
                                ptsUs,
                                MediaCodec.BUFFER_FLAG_END_OF_STREAM
                            )
                            eosSent = true
                        }
                    }
                }
            }

            if (drainAudioOutput(codec, bufferInfo) && eosSent) {
                break
            }
        }
    }

    private fun drainAudioOutput(codec: MediaCodec, bufferInfo: MediaCodec.BufferInfo): Boolean {
        while (true) {
            val outputIndex = try {
                codec.dequeueOutputBuffer(bufferInfo, 0L)
            } catch (e: Exception) {
                Log.w(TAG, "Audio dequeueOutputBuffer error", e)
                return true
            }

            when {
                outputIndex == MediaCodec.INFO_TRY_AGAIN_LATER -> return false
                outputIndex == MediaCodec.INFO_OUTPUT_FORMAT_CHANGED -> {
                    synchronized(muxerLock) {
                        val muxer = mediaMuxer
                        if (muxer != null && audioTrackIndex < 0) {
                            audioTrackIndex = muxer.addTrack(codec.outputFormat)
                            tryStartMuxerLocked()
                        }
                    }
                }
                outputIndex >= 0 -> {
                    val encodedData = codec.getOutputBuffer(outputIndex)
                    if (encodedData != null) {
                        if ((bufferInfo.flags and MediaCodec.BUFFER_FLAG_CODEC_CONFIG) != 0) {
                            bufferInfo.size = 0
                        }
                        if (bufferInfo.size > 0) {
                            synchronized(muxerLock) {
                                if (muxerStarted && audioTrackIndex >= 0) {
                                    encodedData.position(bufferInfo.offset)
                                    encodedData.limit(bufferInfo.offset + bufferInfo.size)
                                    mediaMuxer?.writeSampleData(audioTrackIndex, encodedData, bufferInfo)
                                }
                            }
                        }
                    }
                    codec.releaseOutputBuffer(outputIndex, false)
                    if ((bufferInfo.flags and MediaCodec.BUFFER_FLAG_END_OF_STREAM) != 0) {
                        return true
                    }
                }
            }
        }
    }

    private fun tryStartMuxerLocked() {
        if (!muxerStarted && videoTrackIndex >= 0 && audioTrackIndex >= 0) {
            mediaMuxer?.start()
            muxerStarted = true
            try {
                val params = Bundle().apply {
                    putInt(MediaCodec.PARAMETER_KEY_REQUEST_SYNC_FRAME, 0)
                }
                videoEncoder?.setParameters(params)
            } catch (_: Exception) {
            }
        }
    }

    private fun computeAudioPtsUs(basePtsUs: Long, totalSamples: Long): Long {
        val safeBase = if (basePtsUs >= 0L) basePtsUs else {
            ((System.nanoTime() - recordingStartTimeNs) / 1000L).coerceAtLeast(0L)
        }
        return safeBase + (totalSamples * 1_000_000L) / AUDIO_SAMPLE_RATE
    }

    private fun createMediaMuxer(): MediaMuxer {
        val timestamp = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
        val fileName = "VID_$timestamp.mp4"

        return if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            val values = ContentValues().apply {
                put(MediaStore.Video.Media.DISPLAY_NAME, fileName)
                put(MediaStore.Video.Media.MIME_TYPE, "video/mp4")
                put(
                    MediaStore.Video.Media.RELATIVE_PATH,
                    "${Environment.DIRECTORY_MOVIES}/$ALBUM_FOLDER"
                )
                put(MediaStore.Video.Media.IS_PENDING, 1)
            }
            val resolver = context.contentResolver
            val uri = resolver.insert(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, values)
                ?: throw IllegalStateException("Failed to insert MediaStore record")
            outputUri = uri
            val pfd = resolver.openFileDescriptor(uri, "rw")
                ?: throw IllegalStateException("Failed to open FileDescriptor for $uri")
            outputPfd = pfd
            MediaMuxer(pfd.fileDescriptor, MediaMuxer.OutputFormat.MUXER_OUTPUT_MPEG_4).apply {
                setOrientationHint(90)
            }
        } else {
            val dir = File(
                context.getExternalFilesDir(Environment.DIRECTORY_MOVIES),
                ALBUM_FOLDER
            ).apply { mkdirs() }
            val file = File(dir, fileName)
            legacyOutputFile = file
            MediaMuxer(file.absolutePath, MediaMuxer.OutputFormat.MUXER_OUTPUT_MPEG_4).apply {
                setOrientationHint(90)
            }
        }
    }

    private fun finalizeMuxerAndMediaStore(): String? {
        var success = false
        synchronized(muxerLock) {
            try {
                if (muxerStarted) {
                    mediaMuxer?.stop()
                    success = true
                }
            } catch (e: Exception) {
                Log.e(TAG, "MediaMuxer.stop failed", e)
            } finally {
                try {
                    mediaMuxer?.release()
                } catch (_: Exception) {
                }
                mediaMuxer = null
                muxerStarted = false
            }
            Unit
        }

        // If recording to temp file, just return the path (verify file exists and has content)
        if (isTempFileRecording) {
            val f = File(tempFilePath)
            return if (success && f.exists() && f.length() > 0L) tempFilePath else null
        }

        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            val uri = outputUri
            try {
                outputPfd?.close()
            } catch (_: Exception) {
            }
            outputPfd = null

            if (uri != null) {
                val resolver = context.contentResolver
                if (success) {
                    val values = ContentValues().apply {
                        put(MediaStore.Video.Media.IS_PENDING, 0)
                    }
                    resolver.update(uri, values, null, null)
                    outputUri = null
                    return "${Environment.DIRECTORY_MOVIES}/$ALBUM_FOLDER"
                } else {
                    resolver.delete(uri, null, null)
                }
            }
            outputUri = null
            return null
        } else {
            val file = legacyOutputFile
            legacyOutputFile = null
            if (file != null && success) {
                MediaScannerConnection.scanFile(
                    context,
                    arrayOf(file.absolutePath),
                    arrayOf("video/mp4"),
                    null
                )
                return file.absolutePath
            }
            file?.delete()
            return null
        }
    }

    private fun releaseCodecsAndResources() {
        try {
            videoEncoder?.stop()
        } catch (_: Exception) {
        }
        try {
            videoEncoder?.release()
        } catch (_: Exception) {
        }
        videoEncoder = null

        try {
            inputSurface?.release()
        } catch (_: Exception) {
        }
        inputSurface = null

        try {
            audioEncoder?.stop()
        } catch (_: Exception) {
        }
        try {
            audioEncoder?.release()
        } catch (_: Exception) {
        }
        audioEncoder = null

        try {
            audioRecord?.release()
        } catch (_: Exception) {
        }
        audioRecord = null
    }

    private fun cleanupOnError() {
        isRecordingFlag.set(false)
        finalizeMuxerAndMediaStore()
        releaseCodecsAndResources()
    }

    private fun joinThreadSafely(thread: Thread?) {
        if (thread == null) return
        try {
            thread.join(THREAD_JOIN_TIMEOUT_MS)
        } catch (_: InterruptedException) {
            Thread.currentThread().interrupt()
        }
    }

    companion object {
        private const val TAG = "VideoRecorder"
        private const val ALBUM_FOLDER = "SmoothLensCam"
        const val VIDEO_WIDTH = 1920
        const val VIDEO_HEIGHT = 1080
        private const val VIDEO_BITRATE_1080P = 18_000_000
        private const val VIDEO_BITRATE_720P = 10_000_000
        private const val VIDEO_FPS = 30
        private const val VIDEO_I_FRAME_INTERVAL = 1

        private const val AUDIO_SAMPLE_RATE = 44100
        private const val AUDIO_CHANNEL_COUNT = 1
        private const val AUDIO_CHANNEL_CONFIG = AudioFormat.CHANNEL_IN_MONO
        private const val AUDIO_FORMAT = AudioFormat.ENCODING_PCM_16BIT
        private const val AUDIO_BITRATE = 128_000
        private const val AUDIO_MIN_BUFFER_BYTES = 4096
        private const val BYTES_PER_MONO_SAMPLE = 2

        private const val CODEC_TIMEOUT_US = 10_000L
        private const val MAX_EOS_WAIT_SPINS = 120
        private const val THREAD_JOIN_TIMEOUT_MS = 2000L
    }
}

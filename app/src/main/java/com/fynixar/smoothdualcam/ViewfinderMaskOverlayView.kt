package com.fynixar.smoothdualcam

import android.content.Context
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.RectF
import android.util.AttributeSet
import android.view.View
import kotlin.math.roundToInt

enum class PhotoOutputRatio(
    val label: String,
    val portraitAspect: Float
) {
    RATIO_4_3("4:3", 3f / 4f),
    RATIO_9_16("9:16", 9f / 16f),
    RATIO_1_1("1:1", 1f),
    RATIO_21_9("21:9", 9f / 21f)
}

/**
 * Semi-transparent dark crop mask drawn on top of the 4:3 (3:4 portrait) photo preview
 * so the user sees exact framing for 4:3, 9:16, 1:1, or 21:9 output.
 */
class ViewfinderMaskOverlayView @JvmOverloads constructor(
    context: Context,
    attrs: AttributeSet? = null,
    defStyleAttr: Int = 0
) : View(context, attrs, defStyleAttr) {

    private val density = resources.displayMetrics.density
    private var aspectRatioW = 3
    private var aspectRatioH = 4
    private var outputRatio: PhotoOutputRatio = PhotoOutputRatio.RATIO_4_3
    private val activeCropRect = RectF()

    private val maskPaint = Paint().apply {
        color = Color.parseColor("#B3000000")
        style = Paint.Style.FILL
    }

    private val borderPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#66FFFFFF")
        style = Paint.Style.STROKE
        strokeWidth = 1f * density
    }

    fun setPreviewAspectRatio(widthRatio: Int, heightRatio: Int) {
        if (aspectRatioW != widthRatio || aspectRatioH != heightRatio) {
            aspectRatioW = widthRatio
            aspectRatioH = heightRatio
            requestLayout()
        }
    }

    fun setPhotoOutputRatio(ratio: PhotoOutputRatio) {
        if (outputRatio != ratio) {
            outputRatio = ratio
            invalidate()
        }
    }

    override fun onMeasure(widthMeasureSpec: Int, heightMeasureSpec: Int) {
        val availWidth = MeasureSpec.getSize(widthMeasureSpec)
        val availHeight = MeasureSpec.getSize(heightMeasureSpec)
        if (availWidth <= 0 || availHeight <= 0) {
            super.onMeasure(widthMeasureSpec, heightMeasureSpec)
            return
        }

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

    override fun onDraw(canvas: Canvas) {
        super.onDraw(canvas)
        val w = width.toFloat()
        val h = height.toFloat()
        if (w <= 0f || h <= 0f) return
        if (outputRatio == PhotoOutputRatio.RATIO_4_3) return

        val viewAspect = w / h
        val targetAspect = outputRatio.portraitAspect
        val cropW: Float
        val cropH: Float
        if (targetAspect < viewAspect) {
            cropH = h
            cropW = h * targetAspect
        } else {
            cropW = w
            cropH = w / targetAspect
        }

        val left = (w - cropW) * 0.5f
        val top = (h - cropH) * 0.5f
        val right = left + cropW
        val bottom = top + cropH
        activeCropRect.set(left, top, right, bottom)

        // Draw 4 surrounding semi-transparent bars without touching the center frame
        if (top > 0.5f) {
            canvas.drawRect(0f, 0f, w, top, maskPaint)
        }
        if (bottom < h - 0.5f) {
            canvas.drawRect(0f, bottom, w, h, maskPaint)
        }
        if (left > 0.5f) {
            canvas.drawRect(0f, top, left, bottom, maskPaint)
        }
        if (right < w - 0.5f) {
            canvas.drawRect(right, top, w, bottom, maskPaint)
        }
        canvas.drawRect(activeCropRect, borderPaint)
    }
}

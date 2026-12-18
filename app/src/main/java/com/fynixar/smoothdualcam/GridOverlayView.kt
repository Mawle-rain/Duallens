package com.fynixar.smoothdualcam

import android.content.Context
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.util.AttributeSet
import android.view.View
import kotlin.math.roundToInt

/**
 * Preview-only 3x3 rule-of-thirds overlay matching the 9:16 portrait preview frame.
 * Drawn as an Android View layer above GLSurfaceView so it is never recorded into MP4 output.
 */
class GridOverlayView @JvmOverloads constructor(
    context: Context,
    attrs: AttributeSet? = null,
    defStyleAttr: Int = 0
) : View(context, attrs, defStyleAttr) {

    private val density = resources.displayMetrics.density
    private var aspectRatioW = 9
    private var aspectRatioH = 16

    fun setPreviewAspectRatio(widthRatio: Int, heightRatio: Int) {
        if (aspectRatioW != widthRatio || aspectRatioH != heightRatio) {
            aspectRatioW = widthRatio
            aspectRatioH = heightRatio
            requestLayout()
        }
    }

    private val shadowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#33000000")
        strokeWidth = 2.0f * density
        style = Paint.Style.STROKE
    }

    private val linePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#66FFFFFF")
        strokeWidth = 0.9f * density
        style = Paint.Style.STROKE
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

        val x1 = w / 3f
        val x2 = w * 2f / 3f
        val y1 = h / 3f
        val y2 = h * 2f / 3f

        // Subtle shadow then crisp 1px-ish white lines
        drawGridLines(canvas, w, h, x1, x2, y1, y2, shadowPaint)
        drawGridLines(canvas, w, h, x1, x2, y1, y2, linePaint)
    }

    private fun drawGridLines(
        canvas: Canvas,
        w: Float,
        h: Float,
        x1: Float,
        x2: Float,
        y1: Float,
        y2: Float,
        paint: Paint
    ) {
        canvas.drawLine(x1, 0f, x1, h, paint)
        canvas.drawLine(x2, 0f, x2, h, paint)
        canvas.drawLine(0f, y1, w, y1, paint)
        canvas.drawLine(0f, y2, w, y2, paint)
    }
}

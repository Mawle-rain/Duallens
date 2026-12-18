package com.fynixar.smoothdualcam

import android.animation.ValueAnimator
import android.content.Context
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.util.AttributeSet
import android.view.View
import android.view.animation.DecelerateInterpolator

/**
 * Displays an animated yellow focus reticle at the tapped preview point for 1.5 seconds.
 */
class FocusIndicatorView @JvmOverloads constructor(
    context: Context,
    attrs: AttributeSet? = null,
    defStyleAttr: Int = 0
) : View(context, attrs, defStyleAttr) {

    private val density = resources.displayMetrics.density
    private val baseBoxHalfSize = 32f * density

    private var tapX = -1f
    private var tapY = -1f
    private var reticleScale = 1f
    private var reticleAlpha = 0f

    private var popAnimator: ValueAnimator? = null
    private var fadeAnimator: ValueAnimator? = null

    private val strokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FFFFD60A")
        strokeWidth = 1.8f * density
        style = Paint.Style.STROKE
    }

    private val hideRunnable = Runnable {
        fadeAnimator?.cancel()
        fadeAnimator = ValueAnimator.ofFloat(reticleAlpha, 0f).apply {
            duration = 250L
            addUpdateListener { anim ->
                reticleAlpha = anim.animatedValue as Float
                invalidate()
            }
            start()
        }
    }

    fun showFocusAt(x: Float, y: Float) {
        removeCallbacks(hideRunnable)
        popAnimator?.cancel()
        fadeAnimator?.cancel()

        tapX = x
        tapY = y
        reticleAlpha = 1f

        popAnimator = ValueAnimator.ofFloat(1.35f, 1.0f).apply {
            duration = 180L
            interpolator = DecelerateInterpolator()
            addUpdateListener { anim ->
                reticleScale = anim.animatedValue as Float
                invalidate()
            }
            start()
        }

        postDelayed(hideRunnable, 1500L)
    }

    override fun onDetachedFromWindow() {
        removeCallbacks(hideRunnable)
        popAnimator?.cancel()
        fadeAnimator?.cancel()
        super.onDetachedFromWindow()
    }

    override fun onDraw(canvas: Canvas) {
        super.onDraw(canvas)
        if (reticleAlpha <= 0.01f || tapX < 0f || tapY < 0f) return

        val half = baseBoxHalfSize * reticleScale
        val tick = 7f * density
        val alphaInt = (reticleAlpha * 255f).toInt().coerceIn(0, 255)

        strokePaint.alpha = alphaInt
        canvas.drawRect(tapX - half, tapY - half, tapX + half, tapY + half, strokePaint)

        // Subtle inner edge ticks like iOS camera reticle
        canvas.drawLine(tapX, tapY - half, tapX, tapY - half + tick, strokePaint)
        canvas.drawLine(tapX, tapY + half - tick, tapX, tapY + half, strokePaint)
        canvas.drawLine(tapX - half, tapY, tapX - half + tick, tapY, strokePaint)
        canvas.drawLine(tapX + half - tick, tapY, tapX + half, tapY, strokePaint)
    }
}

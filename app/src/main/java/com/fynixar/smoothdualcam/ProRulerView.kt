package com.fynixar.smoothdualcam

import android.annotation.SuppressLint
import android.content.Context
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.RectF
import android.graphics.Typeface
import android.util.AttributeSet
import android.view.HapticFeedbackConstants
import android.view.MotionEvent
import android.view.View
import kotlin.math.roundToInt

/**
 * Horizontal pro camera ruler bar supporting both EV (-2.0..+2.0) and
 * discrete manual Photo parameters (Focus, Shutter, ISO, WB) with Auto at index 0.
 */
class ProRulerView @JvmOverloads constructor(
    context: Context,
    attrs: AttributeSet? = null,
    defStyleAttr: Int = 0
) : View(context, attrs, defStyleAttr) {

    var onIndexChanged: ((index: Int, fromUser: Boolean) -> Unit)? = null

    private val density = resources.displayMetrics.density
    private var tickCount: Int = 41
    private var selectedIndex: Int = 20
    private var majorInterval: Int = 5
    private var centerZeroIndex: Int = 20
    private var anchorLabels: Map<Int, String> = emptyMap()

    private var lastTouchX = 0f
    private var dragAccumulatorPx = 0f

    private val bgRect = RectF()

    private val trackPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#26FFFFFF")
        strokeWidth = 1f * density
    }

    private val tickPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        strokeCap = Paint.Cap.ROUND
    }

    private val needlePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FFFFD60A")
        strokeWidth = 2.4f * density
        strokeCap = Paint.Cap.ROUND
    }

    private val labelPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#B8FFFFFF")
        textSize = 9.5f * density
        typeface = Typeface.create(Typeface.MONOSPACE, Typeface.BOLD)
        fontFeatureSettings = "tnum"
        textAlign = Paint.Align.CENTER
    }

    init {
        isHapticFeedbackEnabled = true
    }

    fun configure(
        count: Int,
        initialIndex: Int,
        majorStep: Int = 5,
        zeroIndex: Int = -1,
        labels: Map<Int, String> = emptyMap()
    ) {
        tickCount = count.coerceAtLeast(2)
        majorInterval = majorStep.coerceAtLeast(1)
        centerZeroIndex = zeroIndex
        anchorLabels = labels
        selectedIndex = initialIndex.coerceIn(0, tickCount - 1)
        invalidate()
    }

    fun setSelectedIndex(index: Int, notify: Boolean = false) {
        val clamped = index.coerceIn(0, tickCount - 1)
        if (clamped != selectedIndex) {
            selectedIndex = clamped
            invalidate()
            if (notify) {
                onIndexChanged?.invoke(clamped, false)
            }
        }
    }

    override fun onMeasure(widthMeasureSpec: Int, heightMeasureSpec: Int) {
        val w = MeasureSpec.getSize(widthMeasureSpec)
        val desiredH = (44f * density).roundToInt()
        setMeasuredDimension(w, resolveSize(desiredH, heightMeasureSpec))
    }

    override fun onDraw(canvas: Canvas) {
        super.onDraw(canvas)
        if (width <= 0 || tickCount < 2) return

        val padH = 18f * density
        val usableW = (width - padH * 2f).coerceAtLeast(1f)
        val stepPx = usableW / (tickCount - 1).toFloat()
        val baselineY = height - 15f * density

        bgRect.set(padH, baselineY - 1f, width - padH, baselineY + 1f)
        canvas.drawLine(padH, baselineY, width - padH, baselineY, trackPaint)

        for (i in 0 until tickCount) {
            val x = padH + i * stepPx
            val isSelected = (i == selectedIndex)
            val isZero = (i == centerZeroIndex)
            val isMajor = isZero || anchorLabels.containsKey(i) ||
                (centerZeroIndex >= 0 && ((i - centerZeroIndex) % majorInterval == 0)) ||
                (centerZeroIndex < 0 && (i % majorInterval == 0 || i == tickCount - 1))

            val tickH: Float
            if (isSelected) {
                tickH = 19f * density
            } else if (isMajor) {
                tickH = 14f * density
                tickPaint.strokeWidth = 1.6f * density
                tickPaint.color = if (isZero) {
                    Color.parseColor("#CCFFD60A")
                } else {
                    Color.parseColor("#D9FFFFFF")
                }
            } else {
                tickH = 8f * density
                tickPaint.strokeWidth = 1.0f * density
                tickPaint.color = Color.parseColor("#66FFFFFF")
            }

            if (isSelected) {
                canvas.drawLine(x, baselineY - tickH, x, baselineY + 3f * density, needlePaint)
            } else {
                canvas.drawLine(x, baselineY - tickH, x, baselineY, tickPaint)
            }

            val label = anchorLabels[i]
            if (label != null) {
                labelPaint.color = if (isSelected) {
                    Color.parseColor("#FFFFD60A")
                } else {
                    Color.parseColor("#B8FFFFFF")
                }
                canvas.drawText(label, x, height - 2.5f * density, labelPaint)
            }
        }
    }

    @SuppressLint("ClickableViewAccessibility")
    override fun onTouchEvent(event: MotionEvent): Boolean {
        if (!isEnabled || tickCount < 2) return false
        val padH = 18f * density
        val usableW = (width - padH * 2f).coerceAtLeast(1f)
        val stepPx = usableW / (tickCount - 1).toFloat()

        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                lastTouchX = event.x
                dragAccumulatorPx = 0f
                val tappedIdx = ((event.x - padH) / stepPx).roundToInt().coerceIn(0, tickCount - 1)
                updateIndexFromUser(tappedIdx)
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                val dx = event.x - lastTouchX
                lastTouchX = event.x
                // If tickCount is small, absolute position maps directly; otherwise mix smoothly
                val absIdx = ((event.x - padH) / stepPx).roundToInt().coerceIn(0, tickCount - 1)
                if (absIdx != selectedIndex && kotlin.math.abs(dx) >= 0.5f) {
                    updateIndexFromUser(absIdx)
                }
                return true
            }

            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                parent?.requestDisallowInterceptTouchEvent(false)
                return true
            }
        }
        return super.onTouchEvent(event)
    }

    private fun updateIndexFromUser(newIndex: Int) {
        if (newIndex != selectedIndex) {
            selectedIndex = newIndex
            performHapticFeedback(HapticFeedbackConstants.CLOCK_TICK)
            invalidate()
            onIndexChanged?.invoke(newIndex, true)
        }
    }
}

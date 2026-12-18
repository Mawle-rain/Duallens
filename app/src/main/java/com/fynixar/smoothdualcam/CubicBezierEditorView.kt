package com.fynixar.smoothdualcam

import android.annotation.SuppressLint
import android.content.Context
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.DashPathEffect
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RectF
import android.graphics.Typeface
import android.util.AttributeSet
import android.view.MotionEvent
import android.view.View
import java.util.Locale
import kotlin.math.hypot
import kotlin.math.min

/**
 * Compact dark-themed cubic-bezier easing editor matching the SmoothLensCam HUD.
 *
 * Left: interactive curve graph with draggable P1/P2 handles and previous/next
 * preset arrows. Right: four mini curve preview buttons (Linear, Ease In,
 * Ease Out, Ease In-Out). The original smoothstep curve ("Original") is part of
 * the arrow-cycle preset list as well.
 */
class CubicBezierEditorView @JvmOverloads constructor(
    context: Context,
    attrs: AttributeSet? = null,
    defStyleAttr: Int = 0
) : View(context, attrs, defStyleAttr) {

    /** Invoked continuously while dragging or when a preset is selected. */
    var onEasingChanged: ((CubicBezierEasing) -> Unit)? = null

    /** Invoked on drag release or preset selection so callers can persist. */
    var onEasingCommitted: ((CubicBezierEasing) -> Unit)? = null

    var currentEasing: CubicBezierEasing = CubicBezierEasing.DEFAULT
        private set

    fun setEasing(easing: CubicBezierEasing) {
        currentEasing = easing
        activeHandle = -1
        readoutText = formatReadout(easing)
        invalidate()
    }

    private val density = resources.displayMetrics.density
    private val scaledDensity = resources.displayMetrics.scaledDensity

    private val sidebarWidth = 78f * density
    private val bottomRowHeight = 40f * density
    private val horizontalGraphPad = 20f * density
    private val topGraphPad = 18f * density
    private val bottomGraphGap = 16f * density
    private val gridStep = 11f * density
    private val handleRadius = 8.5f * density
    private val handleActiveAdd = 1.8f * density
    private val handleHitRadius = 34f * density
    private val arrowButtonWidth = 30f * density
    private val arrowButtonHeight = 25f * density

    private val panelRect = RectF()
    private val graphRect = RectF()
    private val sidebarRect = RectF()
    private val graphAreaRect = RectF()
    private val bottomRowRect = RectF()
    private val prevArrowRect = RectF()
    private val nextArrowRect = RectF()
    private val miniBoxRect = RectF()
    private val presetRects = Array(CubicBezierEasing.SIDEBAR_PRESETS.size) { RectF() }

    private val curvePath = Path()
    private val miniPath = Path()

    private var activeHandle = -1
    private var activePointerId = -1
    private var dragOffsetX = 0f
    private var dragOffsetY = 0f
    private var dragMoved = false
    private var readoutText = formatReadout(CubicBezierEasing.DEFAULT)

    // Palette / paints
    private val graphBgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FF1B1B1B")
        style = Paint.Style.FILL
    }
    private val sidebarBgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FF2A2A2D")
        style = Paint.Style.FILL
    }
    private val dividerPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#26FFFFFF")
        style = Paint.Style.STROKE
        strokeWidth = 1f * density
    }
    private val gridPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#12FFFFFF")
        style = Paint.Style.STROKE
        strokeWidth = 0.7f * density
    }
    private val unitBoxPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#B3FFFFFF")
        style = Paint.Style.STROKE
        strokeWidth = 1.2f * density
        pathEffect = DashPathEffect(floatArrayOf(5f * density, 4f * density), 0f)
    }
    private val curvePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FF00E68A")
        style = Paint.Style.STROKE
        strokeWidth = 2.4f * density
        strokeCap = Paint.Cap.ROUND
        strokeJoin = Paint.Join.ROUND
    }
    private val anchorPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FF00E68A")
        style = Paint.Style.FILL
    }
    private val handleLinePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#B8FFFFFF")
        style = Paint.Style.STROKE
        strokeWidth = 1.3f * density
        strokeCap = Paint.Cap.ROUND
    }
    private val handlePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.WHITE
        style = Paint.Style.FILL
    }
    private val handleActiveRingPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#6600E68A")
        style = Paint.Style.FILL
    }
    private val handleActiveStrokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#CC00E68A")
        style = Paint.Style.STROKE
        strokeWidth = 1.6f * density
    }
    private val titleTextPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#F2FFFFFF")
        textSize = 10f * scaledDensity
        typeface = Typeface.create(Typeface.DEFAULT, Typeface.BOLD)
        letterSpacing = 0.08f
        textAlign = Paint.Align.CENTER
    }
    private val readoutTextPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#80FFFFFF")
        textSize = 8.2f * scaledDensity
        typeface = Typeface.create(Typeface.MONOSPACE, Typeface.NORMAL)
        fontFeatureSettings = "tnum"
        textAlign = Paint.Align.CENTER
    }
    private val arrowButtonBgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FF34343A")
        style = Paint.Style.FILL
    }
    private val arrowButtonStrokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#26FFFFFF")
        style = Paint.Style.STROKE
        strokeWidth = 1f * density
    }
    private val arrowTextPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.WHITE
        textSize = 14f * scaledDensity
        typeface = Typeface.create(Typeface.DEFAULT, Typeface.BOLD)
        textAlign = Paint.Align.CENTER
    }
    private val sidebarButtonBgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#14FFFFFF")
        style = Paint.Style.FILL
    }
    private val sidebarButtonActiveBgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#1F00E68A")
        style = Paint.Style.FILL
    }
    private val sidebarButtonBorderPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#24FFFFFF")
        style = Paint.Style.STROKE
        strokeWidth = 1f * density
    }
    private val sidebarButtonActiveBorderPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FF00E68A")
        style = Paint.Style.STROKE
        strokeWidth = 1.8f * density
    }
    private val miniBoxPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#80FFFFFF")
        style = Paint.Style.STROKE
        strokeWidth = 1f * density
        strokeCap = Paint.Cap.ROUND
        pathEffect = DashPathEffect(floatArrayOf(1.4f * density, 2.6f * density), 0f)
    }
    private val miniCurvePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.WHITE
        style = Paint.Style.STROKE
        strokeWidth = 1.7f * density
        strokeCap = Paint.Cap.ROUND
        strokeJoin = Paint.Join.ROUND
    }
    private val miniHandlePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.WHITE
        style = Paint.Style.FILL
    }

    init {
        isClickable = true
        isFocusable = true
    }

    override fun onSizeChanged(w: Int, h: Int, oldw: Int, oldh: Int) {
        super.onSizeChanged(w, h, oldw, oldh)
        val widthF = w.toFloat()
        val heightF = h.toFloat()
        val sideW = min(sidebarWidth, widthF * 0.30f)
        sidebarRect.set(widthF - sideW, 0f, widthF, heightF)
        panelRect.set(0f, 0f, sidebarRect.left, heightF)

        val rowH = min(bottomRowHeight, heightF * 0.32f)
        bottomRowRect.set(panelRect.left, heightF - rowH, panelRect.right, heightF)
        graphAreaRect.set(panelRect.left, 0f, panelRect.right, bottomRowRect.top)

        // Stretch the curve box across the full graph area (rectangular, not 1:1),
        // keeping compact padding for handle circles and endpoint dots at the corners.
        val hPad = min(horizontalGraphPad, panelRect.width() * 0.25f)
        val tPad = min(topGraphPad, bottomRowRect.top * 0.25f)
        val bPad = bottomGraphGap.coerceAtMost((bottomRowRect.top - tPad) * 0.35f)
        graphRect.set(
            hPad,
            tPad,
            (panelRect.right - hPad).coerceAtLeast(hPad + 1f),
            (bottomRowRect.top - bPad).coerceAtLeast(tPad + 1f)
        )

        val rowCenterY = bottomRowRect.centerY()
        prevArrowRect.set(
            bottomRowRect.left + 10f * density,
            rowCenterY - arrowButtonHeight * 0.5f,
            bottomRowRect.left + 10f * density + arrowButtonWidth,
            rowCenterY + arrowButtonHeight * 0.5f
        )
        nextArrowRect.set(
            bottomRowRect.right - 10f * density - arrowButtonWidth,
            rowCenterY - arrowButtonHeight * 0.5f,
            bottomRowRect.right - 10f * density,
            rowCenterY + arrowButtonHeight * 0.5f
        )

        val pad = 5f * density
        val gap = 4f * density
        val count = presetRects.size
        val btnHeight = (heightF - 2f * pad - gap * (count - 1)) / count
        for (i in 0 until count) {
            val top = pad + i * (btnHeight + gap)
            presetRects[i].set(
                sidebarRect.left + pad,
                top,
                sidebarRect.right - pad,
                top + btnHeight
            )
        }
    }

    override fun onDraw(canvas: Canvas) {
        super.onDraw(canvas)

        canvas.drawRect(panelRect, graphBgPaint)
        canvas.drawRect(sidebarRect, sidebarBgPaint)
        canvas.drawLine(sidebarRect.left, 0f, sidebarRect.left, height.toFloat(), dividerPaint)

        // Fine square grid across the entire graph panel, anchored to graphRect
        // so the dashed curve bounds align with grid lines.
        canvas.save()
        canvas.clipRect(panelRect)
        var gx = graphRect.left
        while (gx > panelRect.left + 0.5f) gx -= gridStep
        while (gx <= panelRect.right + 0.5f) {
            canvas.drawLine(gx, panelRect.top, gx, panelRect.bottom, gridPaint)
            gx += gridStep
        }
        var gy = graphRect.top
        while (gy > panelRect.top + 0.5f) gy -= gridStep
        while (gy <= panelRect.bottom + 0.5f) {
            canvas.drawLine(panelRect.left, gy, panelRect.right, gy, gridPaint)
            gy += gridStep
        }
        canvas.restore()

        // Dashed rectangular bounding box: (0,0) bottom-left to (1,1) top-right.
        canvas.drawRect(graphRect, unitBoxPaint)

        val easing = currentEasing
        val p0x = xToPx(0f)
        val p0y = yToPx(0f)
        val p3x = xToPx(1f)
        val p3y = yToPx(1f)
        val p1x = xToPx(easing.x1)
        val p1y = yToPx(easing.y1)
        val p2x = xToPx(easing.x2)
        val p2y = yToPx(easing.y2)

        // Curve path in bright mint green.
        curvePath.reset()
        curvePath.moveTo(p0x, p0y)
        curvePath.cubicTo(p1x, p1y, p2x, p2y, p3x, p3y)
        canvas.drawPath(curvePath, curvePaint)

        // Green anchor dots at (0,0) and (1,1).
        val anchorRadius = 4.2f * density
        canvas.drawCircle(p0x, p0y, anchorRadius, anchorPaint)
        canvas.drawCircle(p3x, p3y, anchorRadius, anchorPaint)

        // White tangent handle lines and draggable handle circles.
        canvas.drawLine(p0x, p0y, p1x, p1y, handleLinePaint)
        canvas.drawLine(p3x, p3y, p2x, p2y, handleLinePaint)
        drawHandle(canvas, p1x, p1y, activeHandle == 0)
        drawHandle(canvas, p2x, p2y, activeHandle == 1)

        // Bottom preset navigation row.
        drawArrowButton(canvas, prevArrowRect, "<")
        drawArrowButton(canvas, nextArrowRect, ">")
        val graphCenterX = bottomRowRect.centerX()
        val titleBaseline = bottomRowRect.top + 16f * density
        canvas.drawText("CUBIC BEZIER EASING", graphCenterX, titleBaseline, titleTextPaint)
        canvas.drawText(readoutText, graphCenterX, bottomRowRect.top + 29f * density, readoutTextPaint)

        // Sidebar mini curve preset buttons.
        for (i in presetRects.indices) {
            drawPresetButton(canvas, presetRects[i], CubicBezierEasing.SIDEBAR_PRESETS[i])
        }
    }

    private fun drawHandle(canvas: Canvas, x: Float, y: Float, active: Boolean) {
        if (active) {
            canvas.drawCircle(x, y, handleRadius + handleActiveAdd + 6f * density, handleActiveRingPaint)
            canvas.drawCircle(x, y, handleRadius + handleActiveAdd + 6f * density, handleActiveStrokePaint)
            canvas.drawCircle(x, y, handleRadius + handleActiveAdd, handlePaint)
        } else {
            canvas.drawCircle(x, y, handleRadius, handlePaint)
        }
    }

    private fun drawArrowButton(canvas: Canvas, rect: RectF, label: String) {
        val radius = 7f * density
        canvas.drawRoundRect(rect, radius, radius, arrowButtonBgPaint)
        canvas.drawRoundRect(rect, radius, radius, arrowButtonStrokePaint)
        val textY = rect.centerY() - (arrowTextPaint.ascent() + arrowTextPaint.descent()) * 0.5f
        canvas.drawText(label, rect.centerX(), textY, arrowTextPaint)
    }

    private fun drawPresetButton(canvas: Canvas, rect: RectF, preset: CubicBezierEasing) {
        val active = currentEasing.matches(preset, PRESET_MATCH_EPSILON)
        val radius = 7f * density
        canvas.drawRoundRect(
            rect,
            radius,
            radius,
            if (active) sidebarButtonActiveBgPaint else sidebarButtonBgPaint
        )
        canvas.drawRoundRect(
            rect,
            radius,
            radius,
            if (active) sidebarButtonActiveBorderPaint else sidebarButtonBorderPaint
        )

        val boxSize = min(rect.width() - 16f * density, rect.height() - 13f * density)
            .coerceAtLeast(8f * density)
        val cx = rect.centerX()
        val cy = rect.centerY()
        miniBoxRect.set(
            cx - boxSize * 0.5f,
            cy - boxSize * 0.5f,
            cx + boxSize * 0.5f,
            cy + boxSize * 0.5f
        )
        canvas.drawRect(miniBoxRect, miniBoxPaint)

        fun miniX(value: Float) = miniBoxRect.left + value * miniBoxRect.width()
        fun miniY(value: Float) = miniBoxRect.bottom - value * miniBoxRect.height()

        val p0x = miniX(0f)
        val p0y = miniY(0f)
        val p1x = miniX(preset.x1)
        val p1y = miniY(preset.y1)
        val p2x = miniX(preset.x2)
        val p2y = miniY(preset.y2)
        val p3x = miniX(1f)
        val p3y = miniY(1f)

        miniPath.reset()
        miniPath.moveTo(p0x, p0y)
        miniPath.cubicTo(p1x, p1y, p2x, p2y, p3x, p3y)
        canvas.drawPath(miniPath, miniCurvePaint)

        val dotRadius = 1.9f * density
        canvas.drawCircle(p1x, p1y, dotRadius, miniHandlePaint)
        canvas.drawCircle(p2x, p2y, dotRadius, miniHandlePaint)
    }

    private fun xToPx(normX: Float): Float {
        return graphRect.left + normX.coerceIn(0f, 1f) * graphRect.width()
    }

    private fun yToPx(normY: Float): Float {
        return graphRect.bottom - normY.coerceIn(0f, 1f) * graphRect.height()
    }

    private fun pxToX(px: Float): Float {
        if (graphRect.width() <= 0f) return 0f
        return ((px - graphRect.left) / graphRect.width()).coerceIn(0f, 1f)
    }

    private fun pxToY(py: Float): Float {
        if (graphRect.height() <= 0f) return 0f
        return ((graphRect.bottom - py) / graphRect.height()).coerceIn(0f, 1f)
    }

    private fun updateHandleFromTouch(touchX: Float, touchY: Float) {
        if (graphRect.width() <= 0f || graphRect.height() <= 0f) return
        val nx = pxToX(touchX)
        val ny = pxToY(touchY)
        val updated = if (activeHandle == 0) {
            CubicBezierEasing(nx, ny, currentEasing.x2, currentEasing.y2)
        } else {
            CubicBezierEasing(currentEasing.x1, currentEasing.y1, nx, ny)
        }
        if (updated != currentEasing) {
            currentEasing = updated
            readoutText = formatReadout(updated)
            onEasingChanged?.invoke(updated)
            invalidate()
        }
    }

    private fun selectPreset(index: Int) {
        val presets = CubicBezierEasing.ALL_PRESETS
        if (index !in presets.indices) return
        currentEasing = presets[index]
        activeHandle = -1
        readoutText = formatReadout(currentEasing)
        invalidate()
        onEasingChanged?.invoke(currentEasing)
        onEasingCommitted?.invoke(currentEasing)
    }

    private fun cyclePreset(delta: Int) {
        val presets = CubicBezierEasing.ALL_PRESETS
        val count = presets.size
        var index = presets.indexOfFirst { currentEasing.matches(it, PRESET_MATCH_EPSILON) }
        if (index < 0) {
            index = if (delta > 0) -1 else 0
        }
        val next = ((index + delta) % count + count) % count
        selectPreset(next)
    }

    private fun findPresetButtonAt(x: Float, y: Float): Int {
        for (i in presetRects.indices) {
            if (presetRects[i].contains(x, y)) return i
        }
        return -1
    }

    @SuppressLint("ClickableViewAccessibility")
    override fun onTouchEvent(event: MotionEvent): Boolean {
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                activePointerId = event.getPointerId(0)
                val x = event.x
                val y = event.y
                if (sidebarRect.contains(x, y)) {
                    val presetIndex = findPresetButtonAt(x, y)
                    if (presetIndex >= 0) selectPreset(presetIndex)
                    return true
                }
                if (bottomRowRect.contains(x, y)) {
                    if (prevArrowRect.contains(x, y)) {
                        cyclePreset(-1)
                        return true
                    }
                    if (nextArrowRect.contains(x, y)) {
                        cyclePreset(1)
                        return true
                    }
                    return true
                }
                if (graphAreaRect.contains(x, y)) {
                    val p1x = xToPx(currentEasing.x1)
                    val p1y = yToPx(currentEasing.y1)
                    val p2x = xToPx(currentEasing.x2)
                    val p2y = yToPx(currentEasing.y2)
                    val d1 = hypot(x - p1x, y - p1y)
                    val d2 = hypot(x - p2x, y - p2y)
                    val hitRadius = maxOf(handleHitRadius, handleRadius * 2f)
                    activeHandle = when {
                        d1 <= hitRadius && d1 <= d2 -> 0
                        d2 <= hitRadius -> 1
                        else -> -1
                    }
                    dragMoved = false
                    if (activeHandle >= 0) {
                        val handleX = if (activeHandle == 0) p1x else p2x
                        val handleY = if (activeHandle == 0) p1y else p2y
                        dragOffsetX = handleX - x
                        dragOffsetY = handleY - y
                        parent?.requestDisallowInterceptTouchEvent(true)
                    }
                    invalidate()
                    return true
                }
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                if (activeHandle >= 0) {
                    val pointerIndex = event.findPointerIndex(activePointerId)
                    if (pointerIndex >= 0) {
                        val x = event.getX(pointerIndex) + dragOffsetX
                        val y = event.getY(pointerIndex) + dragOffsetY
                        val before = currentEasing
                        updateHandleFromTouch(x, y)
                        if (currentEasing != before) dragMoved = true
                    }
                }
                return true
            }

            MotionEvent.ACTION_UP -> {
                if (activeHandle >= 0) {
                    val pointerIndex = event.findPointerIndex(activePointerId)
                    if (pointerIndex >= 0) {
                        val before = currentEasing
                        updateHandleFromTouch(
                            event.getX(pointerIndex) + dragOffsetX,
                            event.getY(pointerIndex) + dragOffsetY
                        )
                        if (currentEasing != before) dragMoved = true
                    }
                    activeHandle = -1
                    parent?.requestDisallowInterceptTouchEvent(false)
                    if (dragMoved) {
                        onEasingCommitted?.invoke(currentEasing)
                    }
                    dragMoved = false
                    invalidate()
                    return true
                }
                return true
            }

            MotionEvent.ACTION_CANCEL -> {
                if (activeHandle >= 0) {
                    activeHandle = -1
                    parent?.requestDisallowInterceptTouchEvent(false)
                    dragMoved = false
                    invalidate()
                }
                return true
            }

            MotionEvent.ACTION_POINTER_UP -> {
                if (activeHandle >= 0 && event.getPointerId(event.actionIndex) == activePointerId) {
                    activeHandle = -1
                    parent?.requestDisallowInterceptTouchEvent(false)
                    if (dragMoved) {
                        onEasingCommitted?.invoke(currentEasing)
                    }
                    dragMoved = false
                    invalidate()
                }
                return true
            }
        }
        return true
    }

    override fun performClick(): Boolean {
        return super.performClick()
    }

    private fun formatReadout(easing: CubicBezierEasing): String {
        return String.format(
            Locale.US,
            "%.2f, %.2f, %.2f, %.2f",
            easing.x1,
            easing.y1,
            easing.x2,
            easing.y2
        )
    }

    companion object {
        private const val PRESET_MATCH_EPSILON = 0.01f
    }
}

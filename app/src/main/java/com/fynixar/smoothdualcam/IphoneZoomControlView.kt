package com.fynixar.smoothdualcam

import android.animation.ValueAnimator
import android.annotation.SuppressLint
import android.content.Context
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RectF
import android.graphics.Typeface
import android.util.AttributeSet
import android.view.HapticFeedbackConstants
import android.view.MotionEvent
import android.view.VelocityTracker
import android.view.View
import android.view.ViewConfiguration
import android.view.animation.DecelerateInterpolator
import java.util.Locale
import kotlin.math.abs
import kotlin.math.exp
import kotlin.math.floor
import kotlin.math.hypot
import kotlin.math.ln
import kotlin.math.roundToInt

/**
 * Rebuilt dual-mode Zoom UI for SmoothLensCam:
 * 1. Compact Preset Capsule: 0.6x (when UW available), 1.1x, 2x, 3x, 5x + animated active pill + Dial toggle.
 * 2. Expanded Logarithmic Precision Dial: true ln(z) scale matching SmoothGlRenderer, UW/Wide zone track,
 *    tap-to-jump major ticks, horizontal scrub with fling inertia, magnetic preset snap, and live HUD badge.
 */
class IphoneZoomControlView @JvmOverloads constructor(
    context: Context,
    attrs: AttributeSet? = null,
    defStyleAttr: Int = 0
) : View(context, attrs, defStyleAttr) {

    var onPresetClicked: ((Float) -> Unit)? = null
    var onManualZoomChanged: ((Float) -> Unit)? = null
    var onZoomDragStateChanged: ((Boolean) -> Unit)? = null

    var isUltrawideAvailable: Boolean = true
        set(value) {
            if (field == value) return
            field = value
            rebuildDialTicks()
            if (!value && currentZoom < 1.0f) {
                currentZoom = SmoothGlRenderer.DEFAULT_ZOOM
                lastHapticTenth = (SmoothGlRenderer.DEFAULT_ZOOM * 10f).roundToInt()
                lastWasUltra = false
            }
            activeSlotVisualPos = activePresetIndex(currentZoom).toFloat()
            invalidate()
        }

    var isVideoMode: Boolean = false
        set(value) {
            if (field == value) return
            field = value
            rebuildDialTicks()
            invalidate()
        }

    var currentZoom: Float = SmoothGlRenderer.DEFAULT_ZOOM
        private set

    private data class DialTick(
        val zoom: Float,
        val tier: TickTier,
        val label: String?
    )

    private enum class TickTier {
        MAJOR,
        MEDIUM,
        MINOR
    }

    private val density = resources.displayMetrics.density
    private val touchSlop = ViewConfiguration.get(context).scaledTouchSlop.toFloat()

    // View & bar dimensions (designed to fit cleanly inside the 92dp layout slot)
    private val bottomPad = 4f * density
    private val compactHeight = 42f * density
    private val slotSpacing = 40f * density
    private val dialButtonWidth = 34f * density
    private val compactSidePad = 8f * density
    private val inactiveRadius = 13.5f * density
    private val activeRadius = 16.5f * density

    private val dialHeight = 56f * density
    private val hudPillHeight = 23f * density

    private val compactPillRect = RectF()
    private val dialBgRect = RectF()
    private val hudPillRect = RectF()
    private val dialClipPath = Path()
    private val needleCapPath = Path()

    private var expandProgress = 0f
    private var isDialExpanded = false
    private var expandAnimator: ValueAnimator? = null

    private var activeSlotVisualPos = 1f
    private var slotAnimator: ValueAnimator? = null

    private var hudAlpha = 0f
    private var hudAnimator: ValueAnimator? = null

    private var dialTicks: List<DialTick> = emptyList()

    // Touch / gesture state
    private var downX = 0f
    private var downY = 0f
    private var lastX = 0f
    private var isDragging = false
    private var isInternalSync = false
    private var downOnCompactBar = false
    private var downOnDialToggle = false
    private var downOnHudPill = false
    private var downPresetIndex = -1
    private var velocityTracker: VelocityTracker? = null

    // Fling inertia state
    private var isFlinging = false
    private var flingVelocityPxPerSec = 0f
    private var lastFlingFrameMs = 0L

    private var lastHapticTenth = (SmoothGlRenderer.DEFAULT_ZOOM * 10f).roundToInt()
    private var lastWasUltra = false
    private var pendingPresetTargetZoom: Float? = null
    private var isDragStateNotified = false

    private fun notifyDragState(active: Boolean) {
        if (isDragStateNotified == active) return
        isDragStateNotified = active
        onZoomDragStateChanged?.invoke(active)
    }

    private val collapseRunnable = Runnable {
        if (!isDragging && !isFlinging) {
            animateDialExpanded(false)
        }
    }

    private val hideHudRunnable = Runnable {
        if (!isDialExpanded && !isDragging && !isFlinging) {
            animateHudAlpha(0f)
        }
    }

    private val flingRunnable = object : Runnable {
        override fun run() {
            if (!isFlinging) return
            val nowMs = android.os.SystemClock.uptimeMillis()
            val dtSec = ((nowMs - lastFlingFrameMs).coerceIn(4L, 32L)) / 1000f
            lastFlingFrameMs = nowMs

            val dx = flingVelocityPxPerSec * dtSec
            val dialSpanPx = computeDialSpanPx()
            val minZ = minAllowedZoom()
            val curP = zoomToProgress(currentZoom, minZ)
            val nextP = (curP - dx / dialSpanPx).coerceIn(0f, 1f)
            val nextZoom = progressToZoom(nextP, minZ)

            applyManualDialZoom(nextZoom)

            // Exponential damping
            val decay = exp((-FLING_DECAY_RATE * dtSec).toDouble()).toFloat()
            flingVelocityPxPerSec *= decay

            val hitEdge = (nextP <= 0.0001f && dx > 0f) || (nextP >= 0.9999f && dx < 0f)
            if (abs(flingVelocityPxPerSec) < MIN_FLING_VELOCITY_DP * density || hitEdge) {
                isFlinging = false
                snapNearPresetOnRelease()
                notifyDragState(false)
                scheduleAutoCollapse()
            } else {
                postOnAnimation(this)
            }
        }
    }

    // Paints
    private val pillBgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#A6101216")
        style = Paint.Style.FILL
    }

    private val pillBorderPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#38FFFFFF")
        style = Paint.Style.STROKE
        strokeWidth = 1f * density
    }

    private val dividerPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#2EFFFFFF")
        strokeWidth = 1f * density
    }

    private val circleInactivePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#1FFFFFFF")
        style = Paint.Style.FILL
    }

    private val circleActivePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#E0181B21")
        style = Paint.Style.FILL
    }

    private val circleActiveRingPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#88FFD60A")
        style = Paint.Style.STROKE
        strokeWidth = 1.3f * density
    }

    private val textInactivePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#EBFFFFFF")
        textSize = 10.5f * density
        typeface = Typeface.create(Typeface.DEFAULT, Typeface.BOLD)
        fontFeatureSettings = "tnum"
        textAlign = Paint.Align.CENTER
    }

    private val textActivePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FFFFD60A")
        textSize = 11.5f * density
        typeface = Typeface.create(Typeface.DEFAULT, Typeface.BOLD)
        fontFeatureSettings = "tnum"
        textAlign = Paint.Align.CENTER
    }

    private val dialIconPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#D9FFFFFF")
        strokeWidth = 1.5f * density
        strokeCap = Paint.Cap.ROUND
    }

    private val dialBgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#C40C0E12")
        style = Paint.Style.FILL
    }

    private val trackZonePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        strokeWidth = 1.8f * density
        strokeCap = Paint.Cap.ROUND
    }

    private val dialTickPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.WHITE
        strokeCap = Paint.Cap.ROUND
    }

    private val dialNeedlePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FFFFD60A")
        strokeWidth = 2.4f * density
        strokeCap = Paint.Cap.ROUND
    }

    private val dialNeedleCapPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FFFFD60A")
        style = Paint.Style.FILL
    }

    private val dialLabelPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#D9FFFFFF")
        textSize = 10f * density
        typeface = Typeface.create(Typeface.DEFAULT, Typeface.BOLD)
        fontFeatureSettings = "tnum"
        textAlign = Paint.Align.CENTER
    }

    private val hudBgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#CC0E1014")
        style = Paint.Style.FILL
    }

    private val hudZoomPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#FFFFD60A")
        textSize = 11.5f * density
        typeface = Typeface.create(Typeface.MONOSPACE, Typeface.BOLD)
        fontFeatureSettings = "tnum"
        textAlign = Paint.Align.LEFT
    }

    private val hudLensPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#CCFFFFFF")
        textSize = 10f * density
        typeface = Typeface.create(Typeface.MONOSPACE, Typeface.BOLD)
        textAlign = Paint.Align.LEFT
    }

    init {
        isHapticFeedbackEnabled = true
        rebuildDialTicks()
        activeSlotVisualPos = activePresetIndex(currentZoom).toFloat()
    }

    override fun onDetachedFromWindow() {
        removeCallbacks(collapseRunnable)
        removeCallbacks(hideHudRunnable)
        removeCallbacks(flingRunnable)
        isFlinging = false
        isDragging = false
        notifyDragState(false)
        expandAnimator?.cancel()
        slotAnimator?.cancel()
        hudAnimator?.cancel()
        recycleVelocityTracker()
        super.onDetachedFromWindow()
    }

    fun collapseIfExpanded() {
        if (isDialExpanded) {
            stopFling()
            animateDialExpanded(false)
        }
    }

    fun syncRenderedZoom(zoom: Float) {
        if (isDragging || isFlinging) return
        isInternalSync = true
        try {
            val minZ = minAllowedZoom()
            val maxZ = getMaxZoom()
            val clamped = zoom.coerceIn(minZ, maxZ)
            lastHapticTenth = (clamped * 10f).roundToInt()
            lastWasUltra = clamped < 1.0f

            val oldLabel = formatZoomLabel(currentZoom)
            val oldIdx = activePresetIndex(currentZoom)
            val newLabel = formatZoomLabel(clamped)
            val newIdx = activePresetIndex(clamped)

            if (abs(clamped - currentZoom) >= 0.0005f) {
                currentZoom = clamped
                val pending = pendingPresetTargetZoom
                if (pending != null) {
                    if (abs(clamped - pending) <= 0.03f) {
                        pendingPresetTargetZoom = null
                        animateSlotTo(newIdx.toFloat())
                    }
                } else if (newIdx != oldIdx) {
                    animateSlotTo(newIdx.toFloat())
                }
                if (expandProgress > 0.01f || hudAlpha > 0.01f || oldLabel != newLabel || oldIdx != newIdx) {
                    invalidate()
                }
            } else if (pendingPresetTargetZoom != null && abs(clamped - pendingPresetTargetZoom!!) <= 0.03f) {
                pendingPresetTargetZoom = null
            }
        } finally {
            isInternalSync = false
        }
    }

    fun syncExternalZoom(zoom: Float, showHud: Boolean = false) {
        isInternalSync = true
        try {
            val minZ = minAllowedZoom()
            val maxZ = getMaxZoom()
            val clamped = zoom.coerceIn(minZ, maxZ)
            lastHapticTenth = (clamped * 10f).roundToInt()
            lastWasUltra = clamped < 1.0f

            val oldIdx = activePresetIndex(currentZoom)
            val newIdx = activePresetIndex(clamped)
            pendingPresetTargetZoom = null
            if (abs(clamped - currentZoom) >= 0.0005f) {
                currentZoom = clamped
                if (newIdx != oldIdx) {
                    animateSlotTo(newIdx.toFloat())
                }
                invalidate()
            }
            if (showHud && !isDialExpanded) {
                showTransientHud()
            }
        } finally {
            isInternalSync = false
        }
    }

    /** Enables/disables zoom control interaction (used by Action Mode to lock zoom). */
    override fun setEnabled(enabled: Boolean) {
        if (this.isEnabled == enabled) return
        super.setEnabled(enabled)
        if (!enabled) {
            // Cancel any ongoing interaction
            isDragging = false
            isFlinging = false
            notifyDragState(false)
            removeCallbacks(flingRunnable)
            removeCallbacks(collapseRunnable)
            removeCallbacks(hideHudRunnable)
            expandAnimator?.cancel()
            slotAnimator?.cancel()
            hudAnimator?.cancel()
            recycleVelocityTracker()
            // Collapse dial if expanded
            if (isDialExpanded) {
                isDialExpanded = false
                expandProgress = 0f
                hudAlpha = 0f
            }
        }
        // Visual feedback
        alpha = if (enabled) 1f else 0.4f
        invalidate()
    }

    override fun onMeasure(widthMeasureSpec: Int, heightMeasureSpec: Int) {
        val w = MeasureSpec.getSize(widthMeasureSpec)
        val desiredH = (92f * density).roundToInt()
        setMeasuredDimension(w, resolveSize(desiredH, heightMeasureSpec))
    }

    override fun onDraw(canvas: Canvas) {
        super.onDraw(canvas)
        if (width <= 0 || height <= 0) return

        val cx = width * 0.5f

        val compactAlpha = (1f - expandProgress * 1.45f).coerceIn(0f, 1f)
        if (compactAlpha > 0.01f) {
            val compactCy = height - bottomPad - compactHeight * 0.5f
            drawCompactBar(canvas, cx, compactCy, compactAlpha)
        }

        if (expandProgress > 0.01f) {
            val dialCy = height - bottomPad - dialHeight * 0.5f
            drawExpandedDial(canvas, cx, dialCy, expandProgress)
        }

        val effectiveHudAlpha = maxOf(expandProgress, hudAlpha).coerceIn(0f, 1f)
        if (effectiveHudAlpha > 0.01f) {
            val dialTop = height - bottomPad - compactHeight - (dialHeight - compactHeight) * expandProgress
            val hudCy = (dialTop - 6f * density - hudPillHeight * 0.5f)
                .coerceAtLeast(hudPillHeight * 0.5f + 2f * density)
            drawHudPill(canvas, cx, hudCy, effectiveHudAlpha)
        }
    }

    private fun drawCompactBar(canvas: Canvas, cx: Float, cy: Float, alpha: Float) {
        val presets = activePresets()
        val barWidth = computeCompactWidth(presets.size)
        val halfW = barWidth * 0.5f
        val halfH = compactHeight * 0.5f
        compactPillRect.set(cx - halfW, cy - halfH, cx + halfW, cy + halfH)

        pillBgPaint.alpha = (166 * alpha).roundToInt()
        pillBorderPaint.alpha = (56 * alpha).roundToInt()
        canvas.drawRoundRect(compactPillRect, halfH, halfH, pillBgPaint)
        canvas.drawRoundRect(compactPillRect, halfH, halfH, pillBorderPaint)

        val presetsStartX = compactPillRect.left + compactSidePad + slotSpacing * 0.5f
        val indicatorIdx = activeSlotVisualPos.coerceIn(0f, (presets.size - 1).toFloat())

        // Inactive circles behind sliding active indicator
        for (i in presets.indices) {
            val slotX = presetsStartX + i * slotSpacing
            circleInactivePaint.alpha = (34 * alpha).roundToInt()
            canvas.drawCircle(slotX, cy, inactiveRadius, circleInactivePaint)

            if (abs(i - indicatorIdx) > 0.35f) {
                textInactivePaint.alpha = (232 * alpha).roundToInt()
                val textY = cy - (textInactivePaint.descent() + textInactivePaint.ascent()) * 0.5f
                canvas.drawText(presetLabelFor(presets[i]), slotX, textY, textInactivePaint)
            }
        }

        // Smoothly sliding active gold circle carrying live zoom readout
        val activeSlotX = presetsStartX + indicatorIdx * slotSpacing
        circleActivePaint.alpha = (224 * alpha).roundToInt()
        circleActiveRingPaint.alpha = (145 * alpha).roundToInt()
        canvas.drawCircle(activeSlotX, cy, activeRadius, circleActivePaint)
        canvas.drawCircle(activeSlotX, cy, activeRadius, circleActiveRingPaint)

        textActivePaint.alpha = (255 * alpha).roundToInt()
        val activeTextY = cy - (textActivePaint.descent() + textActivePaint.ascent()) * 0.5f
        canvas.drawText(formatZoomLabel(currentZoom), activeSlotX, activeTextY, textActivePaint)

        // Vertical hairline divider before Dial button
        val dividerX = compactPillRect.right - compactSidePad - dialButtonWidth
        dividerPaint.alpha = (46 * alpha).roundToInt()
        canvas.drawLine(dividerX, cy - 10f * density, dividerX, cy + 10f * density, dividerPaint)

        // Precision Dial Toggle Icon (5 crisp vertical ruler bars)
        val iconCx = dividerX + dialButtonWidth * 0.5f
        val barGap = 4.0f * density
        val nonPresetActive = !isAtAnyPreset(currentZoom)
        for (offsetIdx in -2..2) {
            val bx = iconCx + offsetIdx * barGap
            val barHalfH = when (abs(offsetIdx)) {
                0 -> 7.5f * density
                1 -> 5.0f * density
                else -> 3.0f * density
            }
            if (offsetIdx == 0 && nonPresetActive) {
                dialIconPaint.color = Color.parseColor("#FFFFD60A")
                dialIconPaint.alpha = (255 * alpha).roundToInt()
            } else {
                dialIconPaint.color = Color.WHITE
                dialIconPaint.alpha = ((if (offsetIdx == 0) 235 else 150) * alpha).roundToInt()
            }
            canvas.drawLine(bx, cy - barHalfH, bx, cy + barHalfH, dialIconPaint)
        }
    }

    private fun drawExpandedDial(canvas: Canvas, cx: Float, cy: Float, expand: Float) {
        val presets = activePresets()
        val baseHalfW = computeCompactWidth(presets.size) * 0.5f
        val maxHalfW = (width * 0.5f - 14f * density).coerceAtLeast(baseHalfW)
        val curHalfW = baseHalfW + (maxHalfW - baseHalfW) * expand
        val curHalfH = compactHeight * 0.5f + (dialHeight * 0.5f - compactHeight * 0.5f) * expand

        dialBgRect.set(cx - curHalfW, cy - curHalfH, cx + curHalfW, cy + curHalfH)
        dialBgPaint.alpha = (196 * expand).roundToInt()
        pillBorderPaint.alpha = (60 * expand).roundToInt()
        canvas.drawRoundRect(dialBgRect, curHalfH, curHalfH, dialBgPaint)
        canvas.drawRoundRect(dialBgRect, curHalfH, curHalfH, pillBorderPaint)

        val minZ = minAllowedZoom()
        val dialSpanPx = computeDialSpanPx()
        val currentProgress = zoomToProgress(currentZoom, minZ)
        val baselineY = dialBgRect.bottom - 12f * density
        val tickAreaHalfW = (curHalfW - 14f * density).coerceAtLeast(1f)

        dialClipPath.reset()
        dialClipPath.addRoundRect(
            dialBgRect.left + 4f * density,
            dialBgRect.top,
            dialBgRect.right - 4f * density,
            dialBgRect.bottom,
            curHalfH,
            curHalfH,
            Path.Direction.CW
        )

        canvas.save()
        canvas.clipPath(dialClipPath)

        // Subtle zone baseline track (cyan for Ultrawide < 1.0x, soft white for Wide >= 1.0x)
        val oneX = cx + (zoomToProgress(1.0f, minZ) - currentProgress) * dialSpanPx
        val trackLeft = cx - tickAreaHalfW
        val trackRight = cx + tickAreaHalfW
        if (isUltrawideAvailable && oneX > trackLeft) {
            val uwRight = oneX.coerceAtMost(trackRight)
            trackZonePaint.color = Color.parseColor("#38BDF8")
            trackZonePaint.alpha = (110 * expand).roundToInt()
            canvas.drawLine(trackLeft, baselineY, uwRight, baselineY, trackZonePaint)
        }
        if (oneX < trackRight) {
            val wideLeft = oneX.coerceAtLeast(trackLeft)
            trackZonePaint.color = Color.WHITE
            trackZonePaint.alpha = (46 * expand).roundToInt()
            canvas.drawLine(wideLeft, baselineY, trackRight, baselineY, trackZonePaint)
        }

        // Logarithmic ticks
        for (tick in dialTicks) {
            val tickP = zoomToProgress(tick.zoom, minZ)
            val dx = (tickP - currentProgress) * dialSpanPx
            if (abs(dx) > tickAreaHalfW + 14f * density) continue

            val normEdge = (abs(dx) / tickAreaHalfW).coerceIn(0f, 1f)
            val edgeAlpha = (1f - normEdge * normEdge * 0.92f) * expand
            if (edgeAlpha <= 0.03f) continue

            val arcDrop = normEdge * normEdge * 3.5f * density
            val tickX = cx + dx
            val tickBottom = baselineY + arcDrop
            val isNearNeedle = abs(dx) < 5f * density
            val isUwTick = tick.zoom < 0.995f
            val isBoundaryTick = abs(tick.zoom - 1.0f) < 0.01f

            val tickH: Float
            when (tick.tier) {
                TickTier.MAJOR -> {
                    tickH = 16f * density
                    dialTickPaint.strokeWidth = 1.8f * density
                    dialTickPaint.color = when {
                        isNearNeedle -> Color.parseColor("#FFFFD60A")
                        isBoundaryTick -> Color.parseColor("#FFE8F4FF")
                        isUwTick -> Color.parseColor("#FF7DD3FC")
                        else -> Color.WHITE
                    }
                    dialTickPaint.alpha = (238 * edgeAlpha).roundToInt()
                }
                TickTier.MEDIUM -> {
                    tickH = 11f * density
                    dialTickPaint.strokeWidth = 1.3f * density
                    dialTickPaint.color = if (isUwTick) Color.parseColor("#FF7DD3FC") else Color.WHITE
                    dialTickPaint.alpha = (170 * edgeAlpha).roundToInt()
                }
                TickTier.MINOR -> {
                    tickH = 7f * density
                    dialTickPaint.strokeWidth = 1.0f * density
                    dialTickPaint.color = if (isUwTick) Color.parseColor("#FF7DD3FC") else Color.WHITE
                    dialTickPaint.alpha = (95 * edgeAlpha).roundToInt()
                }
            }

            canvas.drawLine(tickX, tickBottom - tickH, tickX, tickBottom, dialTickPaint)

            if (tick.label != null) {
                dialLabelPaint.color = if (isNearNeedle) {
                    Color.parseColor("#FFFFD60A")
                } else if (isUwTick) {
                    Color.parseColor("#FFBAE6FD")
                } else {
                    Color.WHITE
                }
                dialLabelPaint.alpha = (225 * edgeAlpha).roundToInt()
                canvas.drawText(tick.label, tickX, tickBottom - tickH - 5f * density, dialLabelPaint)
            }
        }

        // Fixed Center Gold Needle + Top Triangle Pointer
        dialNeedlePaint.alpha = (255 * expand).roundToInt()
        dialNeedleCapPaint.alpha = (255 * expand).roundToInt()
        val needleTop = dialBgRect.top + 8f * density
        val needleBottom = baselineY + 3f * density
        canvas.drawLine(cx, needleTop + 3f * density, cx, needleBottom, dialNeedlePaint)

        needleCapPath.reset()
        needleCapPath.moveTo(cx - 4.2f * density, needleTop)
        needleCapPath.lineTo(cx + 4.2f * density, needleTop)
        needleCapPath.lineTo(cx, needleTop + 5f * density)
        needleCapPath.close()
        canvas.drawPath(needleCapPath, dialNeedleCapPaint)

        canvas.restore()
    }

    private fun drawHudPill(canvas: Canvas, cx: Float, cy: Float, alpha: Float) {
        val zoomStr = formatZoomLabel(currentZoom)
        val isUltra = currentZoom < 1.0f
        val lensStr = if (isUltra) "UW" else "WIDE"
        val sepStr = " • "
        val chevronStr = if (isDialExpanded) " ▾" else ""

        val zoomW = hudZoomPaint.measureText(zoomStr)
        val sepW = hudLensPaint.measureText(sepStr)
        val lensW = hudLensPaint.measureText(lensStr)
        val chevW = if (chevronStr.isNotEmpty()) hudLensPaint.measureText(chevronStr) else 0f
        val contentW = zoomW + sepW + lensW + chevW
        val pillW = contentW + 22f * density
        val halfH = hudPillHeight * 0.5f

        hudPillRect.set(cx - pillW * 0.5f, cy - halfH, cx + pillW * 0.5f, cy + halfH)
        hudBgPaint.alpha = (205 * alpha).roundToInt()
        pillBorderPaint.alpha = (62 * alpha).roundToInt()
        canvas.drawRoundRect(hudPillRect, halfH, halfH, hudBgPaint)
        canvas.drawRoundRect(hudPillRect, halfH, halfH, pillBorderPaint)

        val baseline = cy - (hudZoomPaint.descent() + hudZoomPaint.ascent()) * 0.5f
        var x = cx - contentW * 0.5f

        hudZoomPaint.alpha = (255 * alpha).roundToInt()
        canvas.drawText(zoomStr, x, baseline, hudZoomPaint)
        x += zoomW

        hudLensPaint.color = Color.parseColor("#88FFFFFF")
        hudLensPaint.alpha = (180 * alpha).roundToInt()
        canvas.drawText(sepStr, x, baseline, hudLensPaint)
        x += sepW

        hudLensPaint.color = if (isUltra) Color.parseColor("#FF38BDF8") else Color.parseColor("#E6FFFFFF")
        hudLensPaint.alpha = (240 * alpha).roundToInt()
        canvas.drawText(lensStr, x, baseline, hudLensPaint)
        x += lensW

        if (chevronStr.isNotEmpty()) {
            hudLensPaint.color = Color.parseColor("#CCFFD60A")
            hudLensPaint.alpha = (230 * alpha).roundToInt()
            canvas.drawText(chevronStr, x, baseline, hudLensPaint)
        }
    }

    @SuppressLint("ClickableViewAccessibility")
    override fun onTouchEvent(event: MotionEvent): Boolean {
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                removeCallbacks(collapseRunnable)
                removeCallbacks(hideHudRunnable)
                stopFling()

                val hitExpandedHud = isDialExpanded &&
                    event.x >= hudPillRect.left - 14f * density &&
                    event.x <= hudPillRect.right + 14f * density &&
                    event.y >= hudPillRect.top - 8f * density &&
                    event.y <= hudPillRect.bottom + 8f * density

                val inCompactBounds = !isDialExpanded &&
                    event.x >= compactPillRect.left - 14f * density &&
                    event.x <= compactPillRect.right + 14f * density &&
                    event.y >= compactPillRect.top - 14f * density &&
                    event.y <= compactPillRect.bottom + 12f * density

                val inDialBounds = isDialExpanded &&
                    event.x >= dialBgRect.left - 8f * density &&
                    event.x <= dialBgRect.right + 8f * density &&
                    event.y >= dialBgRect.top - 10f * density &&
                    event.y <= dialBgRect.bottom + 10f * density

                if (!hitExpandedHud && !inCompactBounds && !inDialBounds) {
                    return false
                }

                parent?.requestDisallowInterceptTouchEvent(true)
                downX = event.x
                downY = event.y
                lastX = event.x
                isDragging = false
                downOnHudPill = hitExpandedHud
                downOnCompactBar = inCompactBounds
                downOnDialToggle = inCompactBounds &&
                    event.x >= (compactPillRect.right - compactSidePad - dialButtonWidth)
                downPresetIndex = if (inCompactBounds && !downOnDialToggle) {
                    findTappedPresetIndex(event.x)
                } else {
                    -1
                }

                recycleVelocityTracker()
                velocityTracker = VelocityTracker.obtain()?.apply {
                    addMovement(event)
                }
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                velocityTracker?.addMovement(event)
                val dxTotal = abs(event.x - downX)
                val dyTotal = abs(event.y - downY)
                val totalDist = hypot(dxTotal, dyTotal)
                val startDragThreshold = if (isDialExpanded) touchSlop else touchSlop * 1.4f

                if (!isDragging && !downOnHudPill && !downOnDialToggle &&
                    totalDist >= startDragThreshold && dxTotal >= dyTotal * 0.8f
                ) {
                    isDragging = true
                    notifyDragState(true)
                    if (!isDialExpanded) {
                        animateDialExpanded(true)
                    }
                    lastX = event.x
                }

                if (isDragging) {
                    val dx = event.x - lastX
                    lastX = event.x

                    val dialSpanPx = computeDialSpanPx()
                    val minZ = minAllowedZoom()
                    val curP = zoomToProgress(currentZoom, minZ)
                    val nextP = (curP - dx / dialSpanPx).coerceIn(0f, 1f)
                    val nextZoom = progressToZoom(nextP, minZ)

                    applyManualDialZoom(nextZoom)
                }
                return true
            }

            MotionEvent.ACTION_UP -> {
                velocityTracker?.let { vt ->
                    vt.addMovement(event)
                    vt.computeCurrentVelocity(1000, MAX_FLING_VELOCITY_DP * density)
                }
                val vx = velocityTracker?.xVelocity ?: 0f
                recycleVelocityTracker()

                val totalDist = hypot(event.x - downX, event.y - downY)
                if (!isDragging && totalDist < touchSlop) {
                    handleTap(event.x)
                    notifyDragState(false)
                } else if (isDragging) {
                    isDragging = false
                    if (abs(vx) > MIN_FLING_VELOCITY_DP * density) {
                        startFling(vx)
                    } else {
                        snapNearPresetOnRelease()
                        notifyDragState(false)
                        scheduleAutoCollapse()
                    }
                } else {
                    notifyDragState(false)
                    if (isDialExpanded) {
                        scheduleAutoCollapse()
                    }
                }

                downOnCompactBar = false
                downOnDialToggle = false
                downOnHudPill = false
                downPresetIndex = -1
                parent?.requestDisallowInterceptTouchEvent(false)
                return true
            }

            MotionEvent.ACTION_CANCEL -> {
                recycleVelocityTracker()
                isDragging = false
                notifyDragState(false)
                downOnCompactBar = false
                downOnDialToggle = false
                downOnHudPill = false
                downPresetIndex = -1
                if (isDialExpanded) {
                    scheduleAutoCollapse()
                }
                parent?.requestDisallowInterceptTouchEvent(false)
                return true
            }
        }
        return super.onTouchEvent(event)
    }

    private fun handleTap(tapX: Float) {
        if (downOnHudPill) {
            performHapticFeedback(HapticFeedbackConstants.CLOCK_TICK)
            animateDialExpanded(false)
            return
        }

        if (downOnDialToggle) {
            performHapticFeedback(HapticFeedbackConstants.CLOCK_TICK)
            animateDialExpanded(!isDialExpanded)
            return
        }

        if (downOnCompactBar) {
            val presets = activePresets()
            val idx = downPresetIndex
            if (idx in presets.indices) {
                val targetZoom = presets[idx]
                performHapticFeedback(HapticFeedbackConstants.CLOCK_TICK)
                if (abs(currentZoom - targetZoom) <= 0.008f) {
                    // Tapping the already-settled active preset opens the fine-tuning dial
                    animateDialExpanded(true)
                } else {
                    pendingPresetTargetZoom = targetZoom
                    animateSlotTo(idx.toFloat())
                    showTransientHud()
                    onPresetClicked?.invoke(targetZoom)
                }
            }
            return
        }

        if (isDialExpanded) {
            val tappedMajor = findNearestMajorTickZoom(tapX)
            if (tappedMajor != null) {
                performHapticFeedback(HapticFeedbackConstants.CLOCK_TICK)
                pendingPresetTargetZoom = tappedMajor
                onPresetClicked?.invoke(tappedMajor)
            }
            scheduleAutoCollapse()
        }
    }

    private fun findNearestMajorTickZoom(tapX: Float): Float? {
        val cx = width * 0.5f
        val minZ = minAllowedZoom()
        val dialSpanPx = computeDialSpanPx()
        val currentP = zoomToProgress(currentZoom, minZ)
        var bestZoom: Float? = null
        var bestDist = 26f * density
        for (tick in dialTicks) {
            if (tick.tier != TickTier.MAJOR) continue
            val tickX = cx + (zoomToProgress(tick.zoom, minZ) - currentP) * dialSpanPx
            val dist = abs(tapX - tickX)
            if (dist < bestDist) {
                bestDist = dist
                bestZoom = tick.zoom
            }
        }
        return bestZoom
    }

    private fun findTappedPresetIndex(x: Float): Int {
        val presets = activePresets()
        val startX = compactPillRect.left + compactSidePad + slotSpacing * 0.5f
        var bestIdx = -1
        var bestDist = slotSpacing * 0.55f
        for (i in presets.indices) {
            val slotX = startX + i * slotSpacing
            val dist = abs(x - slotX)
            if (dist < bestDist) {
                bestDist = dist
                bestIdx = i
            }
        }
        return bestIdx
    }

    private fun startFling(vx: Float) {
        isFlinging = true
        flingVelocityPxPerSec = vx
        lastFlingFrameMs = android.os.SystemClock.uptimeMillis()
        removeCallbacks(flingRunnable)
        postOnAnimation(flingRunnable)
    }

    private fun stopFling() {
        if (isFlinging) {
            isFlinging = false
            removeCallbacks(flingRunnable)
            if (!isDragging) {
                notifyDragState(false)
            }
        }
    }

    private fun snapNearPresetOnRelease() {
        val presets = activePresets()
        for (preset in presets) {
            if (abs(currentZoom - preset) <= MAGNETIC_SNAP_TOLERANCE) {
                if (abs(currentZoom - preset) > 0.0005f) {
                    applyManualDialZoom(preset)
                }
                break
            }
        }
    }

    private fun applyManualDialZoom(zoom: Float) {
        if (isInternalSync) return
        pendingPresetTargetZoom = null

        val minZ = minAllowedZoom()
        val maxZ = getMaxZoom()
        val finalZoom = zoom.coerceIn(minZ, maxZ)

        val newTenth = (finalZoom * 10f).roundToInt()
        val newIsUltra = finalZoom < 1.0f
        if (newTenth != lastHapticTenth || newIsUltra != lastWasUltra) {
            performHapticFeedback(HapticFeedbackConstants.CLOCK_TICK)
            lastHapticTenth = newTenth
            lastWasUltra = newIsUltra
        }

        val oldIdx = activePresetIndex(currentZoom)
        val newIdx = activePresetIndex(finalZoom)
        if (abs(finalZoom - currentZoom) >= 0.0005f) {
            currentZoom = finalZoom
            if (newIdx != oldIdx) {
                activeSlotVisualPos = newIdx.toFloat()
            }
            onManualZoomChanged?.invoke(finalZoom)
            invalidate()
        }
    }

    /** Returns (clampedZoom, wasClamped) for Manual mode boundary enforcement. */
    private fun animateDialExpanded(expanded: Boolean) {
        isDialExpanded = expanded
        if (expanded) {
            removeCallbacks(hideHudRunnable)
            scheduleAutoCollapse()
        } else {
            removeCallbacks(collapseRunnable)
            hudAlpha = 0f
        }

        val target = if (expanded) 1f else 0f
        if (abs(expandProgress - target) < 0.001f) {
            expandProgress = target
            invalidate()
            return
        }

        expandAnimator?.cancel()
        expandAnimator = ValueAnimator.ofFloat(expandProgress, target).apply {
            duration = EXPAND_ANIM_DURATION_MS
            interpolator = DecelerateInterpolator(1.6f)
            addUpdateListener { anim ->
                expandProgress = anim.animatedValue as Float
                invalidate()
            }
            start()
        }
    }

    private fun animateSlotTo(targetSlot: Float) {
        if (abs(activeSlotVisualPos - targetSlot) < 0.01f) {
            activeSlotVisualPos = targetSlot
            return
        }
        slotAnimator?.cancel()
        slotAnimator = ValueAnimator.ofFloat(activeSlotVisualPos, targetSlot).apply {
            duration = 180L
            interpolator = DecelerateInterpolator(1.5f)
            addUpdateListener { anim ->
                activeSlotVisualPos = anim.animatedValue as Float
                invalidate()
            }
            start()
        }
    }

    private fun showTransientHud() {
        removeCallbacks(hideHudRunnable)
        if (hudAlpha < 0.99f) {
            animateHudAlpha(1f)
        }
        postDelayed(hideHudRunnable, HUD_AUTO_HIDE_MS)
    }

    private fun animateHudAlpha(target: Float) {
        if (abs(hudAlpha - target) < 0.01f) {
            hudAlpha = target
            invalidate()
            return
        }
        hudAnimator?.cancel()
        hudAnimator = ValueAnimator.ofFloat(hudAlpha, target).apply {
            duration = if (target > hudAlpha) 120L else 200L
            interpolator = DecelerateInterpolator()
            addUpdateListener { anim ->
                hudAlpha = anim.animatedValue as Float
                invalidate()
            }
            start()
        }
    }

    private fun scheduleAutoCollapse() {
        removeCallbacks(collapseRunnable)
        postDelayed(collapseRunnable, AUTO_COLLAPSE_DELAY_MS)
    }

    private fun recycleVelocityTracker() {
        velocityTracker?.recycle()
        velocityTracker = null
    }

    private fun getMaxZoom(): Float = if (isVideoMode) MAX_VIDEO_ZOOM else MAX_PHOTO_ZOOM

    private fun activePresets(): FloatArray {
        return if (isUltrawideAvailable) {
            if (isVideoMode) PRESETS_WITH_UW_VIDEO else PRESETS_WITH_UW_PHOTO
        } else {
            if (isVideoMode) PRESETS_WIDE_ONLY_VIDEO else PRESETS_WIDE_ONLY_PHOTO
        }
    }

    private fun activePresetIndex(zoom: Float): Int {
        return if (isUltrawideAvailable) {
            if (isVideoMode) {
                when {
                    zoom < 1.0f -> 0
                    zoom < 2.0f -> 1
                    else -> 1  // Cap at 2x index for video mode
                }
            } else {
                when {
                    zoom < 1.0f -> 0
                    zoom < 2.0f -> 1
                    zoom < 3.0f -> 2
                    zoom < 4.95f -> 3
                    else -> 4
                }
            }
        } else {
            if (isVideoMode) {
                when {
                    zoom < 2.0f -> 0
                    else -> 0  // Cap at 2x index for video mode
                }
            } else {
                when {
                    zoom < 2.0f -> 0
                    zoom < 3.0f -> 1
                    zoom < 4.95f -> 2
                    else -> 3
                }
            }
        }
    }

    private fun isAtAnyPreset(zoom: Float): Boolean {
        val presets = activePresets()
        for (p in presets) {
            if (abs(zoom - p) <= 0.04f) return true
        }
        return false
    }

    private fun presetLabelFor(preset: Float): String {
        return formatZoomLabel(preset)
    }

    private fun computeCompactWidth(presetCount: Int): Float {
        return compactSidePad * 2f + presetCount * slotSpacing + dialButtonWidth
    }

    private fun computeDialSpanPx(): Float {
        return (width * 1.15f).coerceAtLeast(340f * density)
    }

    private fun minAllowedZoom(): Float {
        return if (isUltrawideAvailable) 0.6f else 1.0f
    }

    private fun zoomToProgress(zoom: Float, minZ: Float): Float {
        val maxZ = getMaxZoom()
        val z = zoom.coerceIn(minZ, maxZ)
        return (ln((z / minZ).toDouble()) / ln((maxZ / minZ).toDouble())).toFloat().coerceIn(0f, 1f)
    }

    private fun progressToZoom(progress: Float, minZ: Float): Float {
        val maxZ = getMaxZoom()
        val p = progress.coerceIn(0f, 1f)
        return (minZ * exp(p * ln((maxZ / minZ).toDouble()))).toFloat().coerceIn(minZ, maxZ)
    }

    private fun rebuildDialTicks() {
        val ticks = mutableListOf<DialTick>()
        val maxZoom = getMaxZoom()
        if (isUltrawideAvailable) {
            ticks += DialTick(0.6f, TickTier.MAJOR, "0.6")
            ticks += DialTick(0.7f, TickTier.MINOR, null)
            ticks += DialTick(0.8f, TickTier.MEDIUM, null)
            ticks += DialTick(0.9f, TickTier.MINOR, null)
        }
        // 1.0x .. 2.9x every 0.1x (always shown since max is at least 2x)
        for (tenth in 10..29) {
            val z = tenth / 10f
            val tier = when {
                tenth == 10 || tenth == 20 -> TickTier.MAJOR
                tenth == 15 || tenth == 25 -> TickTier.MEDIUM
                else -> TickTier.MINOR
            }
            val label = if (tier == TickTier.MAJOR) (tenth / 10).toString() else null
            ticks += DialTick(z, tier, label)
        }
        // 3.0x+ only in Photo Mode (max 5x) or Video Mode (max 10x)
        if (!isVideoMode) {
            // Photo Mode: 3.0x .. 5.0x every 0.25x
            val highSteps = floatArrayOf(3.0f, 3.25f, 3.5f, 3.75f, 4.0f, 4.25f, 4.5f, 4.75f, 5.0f)
            for (z in highSteps) {
                val tier = when (z) {
                    3.0f, 4.0f, 5.0f -> TickTier.MAJOR
                    3.5f, 4.5f -> TickTier.MEDIUM
                    else -> TickTier.MINOR
                }
                val label = if (tier == TickTier.MAJOR) z.roundToInt().toString() else null
                ticks += DialTick(z, tier, label)
            }
        } else {
            // Video Mode: 3.0x .. 10.0x with coarser steps
            val highSteps = floatArrayOf(3.0f, 4.0f, 5.0f, 6.0f, 7.0f, 8.0f, 9.0f, 10.0f)
            for (z in highSteps) {
                val tier = when (z) {
                    3.0f, 5.0f, 10.0f -> TickTier.MAJOR
                    4.0f, 6.0f, 8.0f -> TickTier.MEDIUM
                    else -> TickTier.MINOR
                }
                val label = if (tier == TickTier.MAJOR) z.roundToInt().toString() else null
                ticks += DialTick(z, tier, label)
            }
        }
        dialTicks = ticks
    }

    companion object {
        private const val MAX_PHOTO_ZOOM = 5.0f
        private const val MAX_VIDEO_ZOOM = 10.0f
        private const val AUTO_COLLAPSE_DELAY_MS = 2200L
        private const val HUD_AUTO_HIDE_MS = 950L
        private const val EXPAND_ANIM_DURATION_MS = 210L
        private const val MAGNETIC_SNAP_TOLERANCE = 0.025f
        private const val FLING_DECAY_RATE = 9.5f
        private const val MIN_FLING_VELOCITY_DP = 180f
        private const val MAX_FLING_VELOCITY_DP = 2400f

        private val PRESETS_WITH_UW_PHOTO = floatArrayOf(0.6f, SmoothGlRenderer.DEFAULT_ZOOM, 2.0f, 3.0f, 5.0f)
        private val PRESETS_WITH_UW_VIDEO = floatArrayOf(0.6f, SmoothGlRenderer.DEFAULT_ZOOM, 2.0f)
        private val PRESETS_WIDE_ONLY_PHOTO = floatArrayOf(SmoothGlRenderer.DEFAULT_ZOOM, 2.0f, 3.0f, 5.0f)
        private val PRESETS_WIDE_ONLY_VIDEO = floatArrayOf(SmoothGlRenderer.DEFAULT_ZOOM, 2.0f)

        fun formatZoomLabel(zoom: Float): String {
            val displayTenths = if (zoom < 1.0f) {
                floor(zoom * 10f + 0.05f).toInt().coerceIn(6, 9)
            } else {
                (zoom * 10f).roundToInt().coerceIn(10, 50)
            }
            return when (displayTenths) {
                10 -> "1x"
                20 -> "2x"
                30 -> "3x"
                40 -> "4x"
                50 -> "5x"
                else -> String.format(Locale.US, "%.1fx", displayTenths / 10f)
            }
        }
    }
}

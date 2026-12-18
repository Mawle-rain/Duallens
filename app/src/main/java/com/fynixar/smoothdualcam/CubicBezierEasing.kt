package com.fynixar.smoothdualcam

import kotlin.math.abs

/**
 * Immutable cubic-bezier easing curve with control points in the unit square.
 *
 * All coordinates are clamped to [0, 1] so zoom easing is always monotonic and
 * never overshoots past the renderer's zoom bounds or lens-switch thresholds.
 */
class CubicBezierEasing(
    x1: Float,
    y1: Float,
    x2: Float,
    y2: Float
) {
    val x1: Float = x1.coerceIn(0f, 1f)
    val y1: Float = y1.coerceIn(0f, 1f)
    val x2: Float = x2.coerceIn(0f, 1f)
    val y2: Float = y2.coerceIn(0f, 1f)

    private val isLinearIdentity: Boolean =
        abs(this.x1) < 1e-6f &&
            abs(this.y1) < 1e-6f &&
            abs(this.x2 - 1f) < 1e-6f &&
            abs(this.y2 - 1f) < 1e-6f

    /** Evaluate the eased progress for raw progress [t] in [0, 1]. Zero-allocation. */
    fun evaluate(t: Float): Float {
        val x = t.coerceIn(0f, 1f)
        if (x == 0f || x == 1f) return x
        if (isLinearIdentity) return x

        // Solve Bx(u) = x with Newton-Raphson, then fall back to bisection when
        // the curve has a flat/zero derivative near an endpoint.
        var u = x
        var converged = false
        for (i in 0 until 8) {
            val error = sampleCurveX(u) - x
            if (abs(error) < NEWTON_EPSILON) {
                converged = true
                break
            }
            val derivative = sampleCurveDerivativeX(u)
            if (abs(derivative) < 1e-6f) break
            val next = u - error / derivative
            if (next < 0f || next > 1f) break
            u = next
        }

        if (!converged && abs(sampleCurveX(u) - x) > BISECTION_TRIGGER_EPSILON) {
            var lo = 0f
            var hi = 1f
            repeat(BISECTION_ITERATIONS) {
                u = (lo + hi) * 0.5f
                val error = sampleCurveX(u) - x
                if (abs(error) < NEWTON_EPSILON) {
                    return sampleCurveY(u).coerceIn(0f, 1f)
                }
                if (error < 0f) {
                    lo = u
                } else {
                    hi = u
                }
            }
        }

        return sampleCurveY(u).coerceIn(0f, 1f)
    }

    private fun sampleCurveX(u: Float): Float {
        val inv = 1f - u
        return 3f * inv * inv * u * x1 +
            3f * inv * u * u * x2 +
            u * u * u
    }

    private fun sampleCurveY(u: Float): Float {
        val inv = 1f - u
        return 3f * inv * inv * u * y1 +
            3f * inv * u * u * y2 +
            u * u * u
    }

    private fun sampleCurveDerivativeX(u: Float): Float {
        val inv = 1f - u
        return 3f * inv * inv * x1 +
            6f * inv * u * (x2 - x1) +
            3f * u * u * (1f - x2)
    }

    fun matches(other: CubicBezierEasing, epsilon: Float = 0.01f): Boolean {
        return abs(x1 - other.x1) <= epsilon &&
            abs(y1 - other.y1) <= epsilon &&
            abs(x2 - other.x2) <= epsilon &&
            abs(y2 - other.y2) <= epsilon
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is CubicBezierEasing) return false
        return x1 == other.x1 && y1 == other.y1 && x2 == other.x2 && y2 == other.y2
    }

    override fun hashCode(): Int {
        var result = x1.hashCode()
        result = 31 * result + y1.hashCode()
        result = 31 * result + x2.hashCode()
        result = 31 * result + y2.hashCode()
        return result
    }

    override fun toString(): String {
        return "CubicBezierEasing($x1, $y1, $x2, $y2)"
    }

    companion object {
        private const val NEWTON_EPSILON = 1e-5f
        private const val BISECTION_TRIGGER_EPSILON = 1e-4f
        private const val BISECTION_ITERATIONS = 24

        val LINEAR = CubicBezierEasing(0.00f, 0.00f, 1.00f, 1.00f)
        val EASE_IN = CubicBezierEasing(0.42f, 0.00f, 1.00f, 1.00f)
        val EASE_OUT = CubicBezierEasing(0.00f, 0.00f, 0.58f, 1.00f)
        val EASE_IN_OUT = CubicBezierEasing(0.42f, 0.00f, 0.58f, 1.00f)

        /**
         * Exact cubic-bezier equivalent of the app's original smoothstep easing
         * `t * t * (3 - 2t)`: with P1=(1/3, 0) and P2=(2/3, 1), Bx(u)=u and
         * By(u)=3u^2 - 2u^3.
         */
        val ORIGINAL = CubicBezierEasing(1f / 3f, 0.00f, 2f / 3f, 1.00f)

        /** Preserves the original resting curve behavior on first launch. */
        val DEFAULT = ORIGINAL

        val SIDEBAR_PRESETS: List<CubicBezierEasing> = listOf(
            LINEAR,
            EASE_IN,
            EASE_OUT,
            EASE_IN_OUT
        )

        val PRESET_NAMES: List<String> = listOf(
            "Linear",
            "Ease In",
            "Ease Out",
            "Ease In-Out",
            "Original"
        )

        val ALL_PRESETS: List<CubicBezierEasing> = SIDEBAR_PRESETS + ORIGINAL
    }
}

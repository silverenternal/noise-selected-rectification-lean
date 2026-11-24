import Research.NoiseSelectedRectification.R7CriticalHeadPrimitiveDerivativeAtom

/-!
# Critical scalar log-tail: finite positive-interval primitive formula

This module applies the fundamental theorem of calculus only on finite
intervals bounded away from zero.  It makes no improper-integral claim.
-/

namespace VPSP.R7CriticalHeadPrimitiveIntervalIntegralAtom

open MeasureTheory
open intervalIntegral
open Set
open VPSP.R7CriticalHeadPrimitiveDerivativeAtom

noncomputable section

/-- The explicit derivative kernel of the critical head primitive. -/
def criticalHeadDerivative (T t : ℝ) : ℝ :=
  Real.exp (t - T) * (1 + T) /
    (2 * Real.sqrt t * (Real.sqrt (1 + t)) ^ 3) *
    ((2 * t ^ 2 + 1) / (1 + t))

/-- On every positive finite interval, the critical head derivative has the
exact primitive increment. -/
theorem integral_criticalHeadDerivative_eq_primitive_sub
    {T a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, criticalHeadDerivative T t) =
      criticalHeadPrimitive T b - criticalHeadPrimitive T a := by
  have hcont : ContinuousOn (criticalHeadDerivative T) (uIcc a b) := by
    rw [uIcc_of_le hab]
    apply ContinuousOn.mul
    · apply ContinuousOn.div
      · exact ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
          continuous_const).continuousOn
      · exact ((continuous_const.mul (Real.continuous_sqrt.comp continuous_id)).mul
          ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).pow 3)).continuousOn
      · intro x hx
        have hxa : a ≤ x := hx.1
        have hxpos : 0 < x := lt_of_lt_of_le ha hxa
        have hsqrtx : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hxpos)
        have hsqrt1x : Real.sqrt (1 + x) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith))
        exact mul_ne_zero (mul_ne_zero (by norm_num) hsqrtx) (pow_ne_zero _ hsqrt1x)
    · apply ContinuousOn.div
      · exact ((continuous_const.mul (continuous_id.pow 2)).add continuous_const).continuousOn
      · exact (continuous_const.add continuous_id).continuousOn
      · intro x hx
        have hxa : a ≤ x := hx.1
        linarith
  have hinter : IntervalIntegrable (criticalHeadDerivative T) volume a b :=
    hcont.intervalIntegrable
  rw [show criticalHeadDerivative T = fun t =>
      Real.exp (t - T) * (1 + T) /
        (2 * Real.sqrt t * (Real.sqrt (1 + t)) ^ 3) *
        ((2 * t ^ 2 + 1) / (1 + t)) by rfl]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_criticalHeadPrimitive (lt_of_lt_of_le ha (by
      rw [uIcc_of_le hab] at ht
      exact ht.1)))
    hinter

/-- The critical head primitive is nonnegative on every positive point. -/
theorem criticalHeadPrimitive_nonneg_of_nonneg_T
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 < t) :
    0 ≤ criticalHeadPrimitive T t := by
  unfold criticalHeadPrimitive
  positivity

/-- On any positive subinterval `[a, b]` of `(0, ∞)`, the critical head
primitive increment `criticalHeadPrimitive T b - criticalHeadPrimitive T a`
coincides with the finite-interval integral of the derivative, and is
bounded above by `criticalHeadPrimitive T b` (the full-head primitive value
at the right endpoint `b`).  This bridges the local interval formula
`integral_criticalHeadDerivative_eq_primitive_sub` into the broader full-head
primitive framework used by `R7CriticalHeadPrimitiveFullHeadAtom`. -/
theorem criticalHeadPrimitive_interval_le_fullHeadPrimitive
    {T a b : ℝ} (hT : 0 ≤ T) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, criticalHeadDerivative T t) ≤ criticalHeadPrimitive T b := by
  have hident :=
    integral_criticalHeadDerivative_eq_primitive_sub (T := T) ha hab
  have hleft : 0 ≤ criticalHeadPrimitive T a :=
    criticalHeadPrimitive_nonneg_of_nonneg_T hT ha
  linarith

end
end VPSP.R7CriticalHeadPrimitiveIntervalIntegralAtom

#print axioms VPSP.R7CriticalHeadPrimitiveIntervalIntegralAtom.integral_criticalHeadDerivative_eq_primitive_sub
#print axioms VPSP.R7CriticalHeadPrimitiveIntervalIntegralAtom.criticalHeadPrimitive_nonneg_of_nonneg_T
#print axioms VPSP.R7CriticalHeadPrimitiveIntervalIntegralAtom.criticalHeadPrimitive_interval_le_fullHeadPrimitive

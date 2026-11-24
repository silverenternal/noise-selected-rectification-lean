import Research.NoiseSelectedRectification.R7CriticalHeadPrimitiveEndpointAtom

/-!
# Critical scalar log-tail: finite-head derivative integrability

For a fixed nonnegative root parameter, the explicit derivative kernel is
integrable on every finite `Ioc (0,b)`.  This is a finite-head fact only.
-/

namespace VPSP.R7CriticalHeadPrimitiveIntegrabilityAtom

open Filter MeasureTheory Set
open intervalIntegral
open VPSP.R7CriticalHeadPrimitiveDerivativeAtom
open VPSP.R7CriticalHeadPrimitiveIntervalIntegralAtom
open VPSP.R7CriticalHeadPrimitiveEndpointAtom

noncomputable section

/-- The critical primitive is continuous on each compact nonnegative head. -/
theorem continuousOn_criticalHeadPrimitive_Icc
    {T b : ℝ} :
    ContinuousOn (criticalHeadPrimitive T) (Icc 0 b) := by
  unfold criticalHeadPrimitive
  apply ContinuousOn.div
  · exact (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      continuous_const).mul (Real.continuous_sqrt.comp continuous_id)).continuousOn
  · exact ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).pow 3).continuousOn
  · intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hpos : 0 < 1 + x := by linarith
    exact pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.2 hpos))

/-- For a nonnegative root parameter, the explicit primitive derivative is
nonnegative throughout a positive finite head. -/
theorem criticalHeadDerivative_nonneg
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 < t) :
    0 ≤ criticalHeadDerivative T t := by
  unfold criticalHeadDerivative
  have h1t : 0 < 1 + t := by linarith
  positivity

/-- The explicit derivative kernel is integrable up to, but excluding, zero.
This derives only fixed-parameter finite-head integrability. -/
theorem integrableOn_criticalHeadDerivative_Ioc
    {T b : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (criticalHeadDerivative T) (Ioc 0 b) := by
  apply intervalIntegral.integrableOn_deriv_of_nonneg
    (continuousOn_criticalHeadPrimitive_Icc)
  · intro x hx
    exact hasDerivAt_criticalHeadPrimitive hx.1
  · intro x hx
    exact criticalHeadDerivative_nonneg hT hx.1

/-- Exact fixed-root finite-head mass formula, now without an unproved
integrability premise.  No uniformity in `T` is claimed. -/
theorem integral_criticalHeadDerivative_Ioc_zero_eq_primitive
    {T b : ℝ} (hT : 0 ≤ T) (hb : 0 < b) :
    (∫ t in Ioc 0 b, criticalHeadDerivative T t) = criticalHeadPrimitive T b :=
by
  have hinter : IntervalIntegrable (criticalHeadDerivative T) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    exact integrableOn_criticalHeadDerivative_Ioc hT
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) b,
      HasDerivAt (criticalHeadPrimitive T) (criticalHeadDerivative T x) x := by
    intro x hx
    exact hasDerivAt_criticalHeadPrimitive hx.1
  have hright : Tendsto (criticalHeadPrimitive T) (nhdsWithin b (Iio b))
      (nhds (criticalHeadPrimitive T b)) := by
    exact (hasDerivAt_criticalHeadPrimitive hb).continuousAt.tendsto.mono_left inf_le_left
  have hftc : (∫ t in (0 : ℝ)..b, criticalHeadDerivative T t) =
      criticalHeadPrimitive T b - 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb hderiv hinter
      (tendsto_criticalHeadPrimitive_nhdsGT_zero T) hright
  rw [intervalIntegral.integral_of_le hb.le] at hftc
  simpa using hftc

end
end VPSP.R7CriticalHeadPrimitiveIntegrabilityAtom

#print axioms VPSP.R7CriticalHeadPrimitiveIntegrabilityAtom.continuousOn_criticalHeadPrimitive_Icc
#print axioms VPSP.R7CriticalHeadPrimitiveIntegrabilityAtom.criticalHeadDerivative_nonneg
#print axioms VPSP.R7CriticalHeadPrimitiveIntegrabilityAtom.integrableOn_criticalHeadDerivative_Ioc
#print axioms VPSP.R7CriticalHeadPrimitiveIntegrabilityAtom.integral_criticalHeadDerivative_Ioc_zero_eq_primitive

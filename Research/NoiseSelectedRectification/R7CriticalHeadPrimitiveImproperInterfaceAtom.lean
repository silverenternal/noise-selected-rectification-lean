import Research.NoiseSelectedRectification.R7CriticalHeadPrimitiveEndpointAtom

/-!
# Critical scalar log-tail: zero-endpoint improper FTC interface

This module exposes the exact `Ioc 0 b` integral identity conditionally on
(1) integrability of the explicit derivative kernel and (2) the separately
supplied right-hand zero-endpoint limit of the primitive.  It does not prove
either analytic premise.
-/

namespace VPSP.R7CriticalHeadPrimitiveImproperInterfaceAtom

open Filter MeasureTheory Set
open intervalIntegral
open VPSP.R7CriticalHeadPrimitiveDerivativeAtom
open VPSP.R7CriticalHeadPrimitiveIntervalIntegralAtom
open VPSP.R7CriticalHeadPrimitiveEndpointAtom

noncomputable section

/-- Conditional improper FTC bridge at the zero endpoint.

The endpoint condition and `IntegrableOn` premise are deliberately explicit:
this theorem does not assert a zero-endpoint asymptotic or derive global
integrability. -/
theorem integral_criticalHeadDerivative_Ioc_zero_eq_primitive
    {T b : ℝ} (hb : 0 < b)
    (hint : IntegrableOn (criticalHeadDerivative T) (Ioc 0 b))
    (hzero : Tendsto (criticalHeadPrimitive T) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0)) :
    (∫ t in Ioc 0 b, criticalHeadDerivative T t) = criticalHeadPrimitive T b := by
  have hinter : IntervalIntegrable (criticalHeadDerivative T) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    exact hint
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) b,
      HasDerivAt (criticalHeadPrimitive T) (criticalHeadDerivative T x) x := by
    intro x hx
    exact hasDerivAt_criticalHeadPrimitive hx.1
  have hright : Tendsto (criticalHeadPrimitive T) (nhdsWithin b (Iio b))
      (nhds (criticalHeadPrimitive T b)) := by
    exact (hasDerivAt_criticalHeadPrimitive hb).continuousAt.tendsto.mono_left inf_le_left
  have hftc : (∫ t in (0 : ℝ)..b, criticalHeadDerivative T t) =
      criticalHeadPrimitive T b - 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb hderiv hinter hzero hright
  rw [intervalIntegral.integral_of_le hb.le] at hftc
  simpa using hftc

/-- Once finite `Ioc` integrability is supplied, the now-proved endpoint
limit discharges the other premise of the conditional improper FTC bridge. -/
theorem integral_criticalHeadDerivative_Ioc_zero_eq_primitive_of_integrable
    {T b : ℝ} (hb : 0 < b)
    (hint : IntegrableOn (criticalHeadDerivative T) (Ioc 0 b)) :
    (∫ t in Ioc 0 b, criticalHeadDerivative T t) = criticalHeadPrimitive T b :=
  integral_criticalHeadDerivative_Ioc_zero_eq_primitive hb hint
    (tendsto_criticalHeadPrimitive_nhdsGT_zero T)

/-- Bridge between the improper-FTC interface and the full-head primitive
formula.  Given only the explicit zero-endpoint right-hand limit of the
primitive (zero, as supplied by the endpoint atom) and the explicit
`IntegrableOn` premise on `Ioc 0 b`, this re-expresses the
`Ioc`-integral of the primitive derivative as the canonical primitive
difference `criticalHeadPrimitive T b - criticalHeadPrimitive T 0`.  No
new analytic fact is asserted: the right-hand zero limit is the endpoint
atom's proved identity, and `criticalHeadPrimitive T 0 = 0` is a direct
evaluation of the explicit primitive definition.  This serves purely as
a transparent bookkeeping layer so the downstream full-head primitive
formula can be read off the improper-FTC interface without re-deriving
either the endpoint limit or the trivial primitive-at-zero value. -/
theorem criticalHeadPrimitive_improper_FTC_fullHead
    {T b : ℝ} (hb : 0 < b)
    (hint : IntegrableOn (criticalHeadDerivative T) (Ioc 0 b)) :
    (∫ t in Ioc 0 b, criticalHeadDerivative T t) =
      criticalHeadPrimitive T b - criticalHeadPrimitive T 0 := by
  have hIoc :
      (∫ t in Ioc 0 b, criticalHeadDerivative T t) = criticalHeadPrimitive T b :=
    integral_criticalHeadDerivative_Ioc_zero_eq_primitive_of_integrable hb hint
  have hzero : criticalHeadPrimitive T 0 = 0 := by
    unfold criticalHeadPrimitive
    simp
  rw [hIoc]
  rw [hzero]
  ring

end
end VPSP.R7CriticalHeadPrimitiveImproperInterfaceAtom

#print axioms VPSP.R7CriticalHeadPrimitiveImproperInterfaceAtom.integral_criticalHeadDerivative_Ioc_zero_eq_primitive
#print axioms VPSP.R7CriticalHeadPrimitiveImproperInterfaceAtom.integral_criticalHeadDerivative_Ioc_zero_eq_primitive_of_integrable
#print axioms VPSP.R7CriticalHeadPrimitiveImproperInterfaceAtom.criticalHeadPrimitive_improper_FTC_fullHead

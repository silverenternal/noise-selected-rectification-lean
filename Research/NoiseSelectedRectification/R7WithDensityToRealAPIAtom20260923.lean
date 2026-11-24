import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# `withDensity` real-density transport API atom

Small reusable wrappers around Mathlib's `withDensity` transport lemmas for a
finite-valued nonnegative real density.  They make no assertion about any R7
posterior, normalizer, or coordinate map.
-/

namespace VPSP.R7WithDensityToRealAPIAtom20260923

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

/-- A real nonnegative density transports a Bochner integral through
`withDensity` as real scalar multiplication on the base measure. -/
theorem integral_withDensity_ofReal_eq_integral_smul
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (p : X → ℝ) (hp_meas : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (g : X → E) :
    ∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal (p x)) =
      ∫ x, p x • g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul
    hp_meas.ennreal_ofReal (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hp_nonneg x)]

/-- For real observables, `withDensity` integrability is exactly weighted
integrability against the original measure. -/
theorem integrable_withDensity_ofReal_iff
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p g : X → ℝ)
    (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x) :
    Integrable g (μ.withDensity (fun x => ENNReal.ofReal (p x))) ↔
      Integrable (fun x => p x * g x) μ := by
  rw [integrable_withDensity_iff hp_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hp_nonneg x)]
  ring

/-- The mass of a finite-valued nonnegative real density is its real weighted
integral, expressed without an ENNReal-to-Real conversion ambiguity. -/
theorem withDensity_ofReal_real_univ_eq_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_integrable : Integrable p μ) :
    (μ.withDensity (fun x => ENNReal.ofReal (p x))).real Set.univ =
      ∫ x, p x ∂μ := by
  rw [Measure.real, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_integrable
      (Filter.Eventually.of_forall fun x => hp_nonneg x),
    ENNReal.toReal_ofReal (integral_nonneg fun x => hp_nonneg x)]

end
end VPSP.R7WithDensityToRealAPIAtom20260923

#print axioms VPSP.R7WithDensityToRealAPIAtom20260923.integral_withDensity_ofReal_eq_integral_smul
#print axioms VPSP.R7WithDensityToRealAPIAtom20260923.integrable_withDensity_ofReal_iff
#print axioms VPSP.R7WithDensityToRealAPIAtom20260923.withDensity_ofReal_real_univ_eq_integral

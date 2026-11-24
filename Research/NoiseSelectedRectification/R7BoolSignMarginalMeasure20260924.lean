import Mathlib
namespace VPSP.R7BoolSignMarginalMeasure20260924
open MeasureTheory
open scoped ENNReal

/-- The total mass of a sign-independent density over counting Bool is twice
its scalar mass. -/
theorem lintegral_bool_prod_const_eq_two
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z : Bool × ℝ, f z.2 ∂(Measure.count.prod volume) =
      2 * ∫⁻ r, f r ∂volume := by
  change ∫⁻ z : Bool × ℝ, (f ∘ Prod.snd) z ∂(Measure.count.prod volume) = _
  rw [MeasureTheory.lintegral_prod _ (hf.comp measurable_snd).aemeasurable]
  rw [MeasureTheory.lintegral_count, tsum_bool]
  simpa [mul_comm, two_mul]
end VPSP.R7BoolSignMarginalMeasure20260924
#print axioms VPSP.R7BoolSignMarginalMeasure20260924.lintegral_bool_prod_const_eq_two

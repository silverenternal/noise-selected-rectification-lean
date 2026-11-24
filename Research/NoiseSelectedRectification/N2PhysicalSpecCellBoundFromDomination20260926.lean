import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant

/-!
# ENNReal cell-bound middleware

An epsilon-dependent physical `Spec` still needs a caller to prove the
pointwise density domination.  This file closes only the analytic conversion
from that domination to the `cellBound` integral inequality.  It makes no
measure transport or geometric identification claim.
-/
namespace VPSP.N2PhysicalSpecCellBoundFromDomination20260926

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- A finite positive scale turns a.e. normalized domination into the
unnormalized `Spec.cellBound` inequality. -/
theorem lintegral_le_scale_mul_of_ae_div_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g G : X → ℝ≥0∞} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hcTop : c ≠ ∞)
    (hdom : ∀ᵐ x ∂μ, g x / c ≤ G x) :
    (∫⁻ x, g x ∂μ) ≤ c * (∫⁻ x, G x ∂μ) := by
  have hpoint : ∀ᵐ x ∂μ, g x ≤ G x * c := by
    filter_upwards [hdom] with x hx
    exact (ENNReal.div_le_iff hc0 hcTop).mp hx
  calc
    (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, G x * c ∂μ := lintegral_mono_ae hpoint
    _ = (∫⁻ x, G x ∂μ) * c := lintegral_mul_const' c G hcTop
    _ = c * (∫⁻ x, G x ∂μ) := by ac_rfl

/-- Restricted-cell form, exposing exactly the hypotheses needed by a
physical `Spec` caller. -/
theorem cellBound_of_ae_normalized_domination
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Set X} {g G : X → ℝ≥0∞} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hcTop : c ≠ ∞)
    (hdom : ∀ᵐ x ∂μ.restrict E, g x / c ≤ G x) :
    (∫⁻ x, g x ∂μ.restrict E) ≤ c *
      (∫⁻ x, G x ∂μ.restrict E) :=
  lintegral_le_scale_mul_of_ae_div_le hc0 hcTop hdom

end
end VPSP.N2PhysicalSpecCellBoundFromDomination20260926

#print axioms VPSP.N2PhysicalSpecCellBoundFromDomination20260926.lintegral_le_scale_mul_of_ae_div_le
#print axioms VPSP.N2PhysicalSpecCellBoundFromDomination20260926.cellBound_of_ae_normalized_domination

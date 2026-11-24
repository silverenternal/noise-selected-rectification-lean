import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conditional physical-density transfer for the N2 majorant

A physical measure represented as a bounded density over the intrinsic source
measure can inherit a source-side finite majorant.  This is deliberately a
measure-theoretic caller interface: it does not identify the NSR Hausdorff
measure with such a density, nor does it provide chart transport.
-/
namespace VPSP.N2PhysicalDensityBoundedTransfer20260926

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- A density bounded by `C` transfers any nonnegative source integral bound
with the same multiplicative constant.  The density and integrand need only be
`AEMeasurable`; the bound is an a.e. source certificate. -/
theorem lintegral_withDensity_le_const_mul
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w g : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g μ)
    (hC : C ≠ ∞) (hbound : ∀ᵐ x ∂μ, w x ≤ C) :
    (∫⁻ x, g x ∂(μ.withDensity w)) ≤ C * ∫⁻ x, g x ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw hg]
  calc
    (∫⁻ x, (w * g) x ∂μ) ≤ ∫⁻ x, (fun x => C * g x) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with x hx
      exact mul_le_mul_right' hx (g x)
    _ = C * ∫⁻ x, g x ∂μ := by
      exact lintegral_const_mul' C g hC

/-- The restricted-cell form used by a physical `Spec`: a bounded density
relative to the restricted intrinsic measure transfers the corresponding
cell-majorant estimate. -/
theorem lintegral_restrict_withDensity_le_const_mul
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {w g : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hs : MeasurableSet s) (hw : AEMeasurable w (μ.restrict s))
    (hg : AEMeasurable g (μ.restrict s)) (hC : C ≠ ∞)
    (hbound : ∀ᵐ x ∂(μ.restrict s), w x ≤ C) :
    (∫⁻ x, g x ∂((μ.restrict s).withDensity w)) ≤
      C * ∫⁻ x, g x ∂(μ.restrict s) := by
  exact lintegral_withDensity_le_const_mul hw hg hC hbound

end
end VPSP.N2PhysicalDensityBoundedTransfer20260926

#print axioms VPSP.N2PhysicalDensityBoundedTransfer20260926.lintegral_withDensity_le_const_mul
#print axioms VPSP.N2PhysicalDensityBoundedTransfer20260926.lintegral_restrict_withDensity_le_const_mul

import Research.NoiseSelectedRectification.N1PureDimensionalGaussianIntegration20260925
import Research.NoiseSelectedRectification.N1GenericFiniteNoiseIntegratedCharge20260925

/-! # Tangent-cell integration after pure-dimensional normal integration -/
namespace VPSP.N1PureDimensionalTangentIntegration20260925

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {T : Type*} [MeasurableSpace T] {ν : Measure T}

/-- Constant-factor tangent integration.  The normal-coordinate theorem is
fed in as an ENNReal pointwise inequality, so this middleware does not hide
any chart, ownership, or integrability premise. -/
theorem lintegral_restrict_le_const_mul
    (cell : Set T)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (f g : T → ℝ≥0∞)
    (hpoint : ∀ᵐ t ∂ν.restrict cell, f t ≤ C * g t) :
    (∫⁻ t in cell, f t ∂ν) ≤ C * (∫⁻ t in cell, g t ∂ν) := by
  calc
    (∫⁻ t in cell, f t ∂ν) ≤ ∫⁻ t in cell, C * g t ∂ν :=
      lintegral_mono_ae hpoint
    _ = C * (∫⁻ t in cell, g t ∂ν) :=
      lintegral_const_mul' _ _ hC

end
end VPSP.N1PureDimensionalTangentIntegration20260925

#print axioms VPSP.N1PureDimensionalTangentIntegration20260925.lintegral_restrict_le_const_mul

namespace VPSP.N1PureDimensionalTangentIntegration20260925

open MeasureTheory Set

variable {T : Type*} [MeasurableSpace T] {ν : Measure T}

/-- The exact measurable-cell handoff used by an allocation caller: an
almost-everywhere pointwise estimate stated on the ambient tangent measure
restricts to the cell measure. -/
theorem ae_restrict_bound_of_ae_on_cell
    (cell : Set T) (hcell : MeasurableSet cell) (P : T → Prop)
    (hP : ∀ᵐ t ∂ν, t ∈ cell → P t) :
    ∀ᵐ t ∂ν.restrict cell, P t := by
  exact (ae_restrict_iff' hcell).2 hP

end VPSP.N1PureDimensionalTangentIntegration20260925

#print axioms VPSP.N1PureDimensionalTangentIntegration20260925.ae_restrict_bound_of_ae_on_cell

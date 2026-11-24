import Research.NoiseSelectedRectification.N2NearLevelCanonicalSubcellCOVAssembly20260926

/-!
# Typed bridge from real Bochner COV to ENNReal lintegrals

The canonical subcell COV interface is real-valued.  This file records the
precise nonnegative-integrable bridge to `ENNReal.ofReal` lintegrals, without
claiming an ambient volume or Hausdorff identity.
-/

namespace VPSP.N2BochnerToENNRealCOVBridge20260926

open MeasureTheory
open scoped ENNReal

noncomputable section

theorem lintegral_ofReal_eq_of_integral_eq
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β)
    (f : α → ℝ) (g : β → ℝ)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hg_nonneg : 0 ≤ᵐ[ν] g)
    (hEq : (∫ x, f x ∂μ) = ∫ y, g y ∂ν) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) =
      ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf hf_nonneg,
    ← ofReal_integral_eq_lintegral_ofReal hg hg_nonneg, hEq]

end
end VPSP.N2BochnerToENNRealCOVBridge20260926

#print axioms VPSP.N2BochnerToENNRealCOVBridge20260926.lintegral_ofReal_eq_of_integral_eq

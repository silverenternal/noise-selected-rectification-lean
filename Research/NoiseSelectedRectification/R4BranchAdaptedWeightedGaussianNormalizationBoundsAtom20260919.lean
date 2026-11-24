import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianLowerMassAtom20260919

/-!
# Two-sided normalization bounds for a fixed-scale branch-adapted Gaussian

The lower-floor and upper-cap atoms compose into an explicit denominator
sandwich.  This is a fixed-scale quantitative fact: it certifies that the
normalization constant is finite and uniformly separated from zero under the
same contact hypotheses.  It does not assert any moving-scale limit.
-/

namespace VPSP.R4BranchAdaptedWeightedGaussianNormalizationBoundsAtom

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom
open VPSP.R4BranchAdaptedWeightedGaussianLowerMassAtom

/-- The weighted nearest-contact Gaussian has an explicit two-sided total mass
bound whenever both selected contact values lie in `[μ,M]`, with `μ > 0`. -/
theorem weightedNearestGaussianEnvelope_mass_sandwich
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ}
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    μ * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) ≤
        ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y ∧
    (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) ≤
        M * (2 * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2)))) := by
  constructor
  · exact integral_weightedNearestGaussianEnvelope_lower hσ hμ h0lo hllo h0M hlM
  · exact integral_weightedNearestGaussianEnvelope_le hσ
      (le_trans hμ.le h0lo) (le_trans hμ.le hllo) h0M hlM

#print axioms weightedNearestGaussianEnvelope_mass_sandwich

end
end VPSP.R4BranchAdaptedWeightedGaussianNormalizationBoundsAtom

import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianMassBoundsAtom
import Research.NoiseSelectedRectification.R4BranchAdaptedNearestGaussianEnvelopeMassBoundsAtom
import Research.NoiseSelectedRectification.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom

/-!
# Explicit positive lower mass for a branch-adapted Gaussian envelope

If both contact weights have a common positive floor, the fixed-scale weighted
nearest-contact envelope has an explicit lower bound on its total mass.  This
is a quantitative denominator atom only; it does not identify a moving law or
prove an NSR-S limit.
-/

namespace VPSP.R4BranchAdaptedWeightedGaussianLowerMassAtom

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
open VPSP.R4BranchAdaptedTwoContactGaussianExactMassAtom
open VPSP.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom
open VPSP.R4BranchAdaptedNearestGaussianEnvelopeMassBoundsAtom
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom

theorem integral_weightedNearestGaussianEnvelope_lower
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ}
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    μ * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) ≤
      ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y := by
  have h0 : 0 ≤ ρ 0 := le_trans hμ.le h0lo
  have hl : 0 ≤ ρ (δ * l) := le_trans hμ.le hllo
  have hweight_floor : ∀ y : ℝ, μ ≤ nearestContactWeight ρ δ l y := by
    intro y
    by_cases h : |y| ≤ |y - l|
    · rw [nearestContactWeight_eq_zero h]
      exact h0lo
    · rw [nearestContactWeight_eq_second (lt_of_not_ge h)]
      exact hllo
  have henv_nonneg : ∀ y : ℝ, 0 ≤ nearestGaussianEnvelope σ l y := by
    intro y
    unfold nearestGaussianEnvelope gaussianProfile
    exact Real.exp_nonneg _
  have hpoint : ∀ y : ℝ,
      μ * nearestGaussianEnvelope σ l y ≤ weightedNearestGaussianEnvelope ρ δ σ l y := by
    intro y
    unfold weightedNearestGaussianEnvelope
    exact mul_le_mul_of_nonneg_right (hweight_floor y) (henv_nonneg y)
  calc
    μ * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) ≤
        μ * ∫ y : ℝ, nearestGaussianEnvelope σ l y := by
      exact mul_le_mul_of_nonneg_left
        (gaussianProfile_mass_le_integral_nearestGaussianEnvelope (l := l) hσ) hμ.le
    _ = ∫ y : ℝ, μ * nearestGaussianEnvelope σ l y := by
      rw [integral_const_mul]
    _ ≤ ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y := by
      exact integral_mono
        ((integrable_nearestGaussianEnvelope (l := l) hσ).const_mul μ)
        (integrable_weightedNearestGaussianEnvelope hσ h0 hl h0M hlM)
        hpoint

#print axioms integral_weightedNearestGaussianEnvelope_lower

end
end VPSP.R4BranchAdaptedWeightedGaussianLowerMassAtom

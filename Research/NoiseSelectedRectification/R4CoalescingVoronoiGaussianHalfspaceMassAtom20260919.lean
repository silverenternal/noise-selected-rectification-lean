import Research.NoiseSelectedRectification.R4CoalescingVoronoiGaussianBranchAtom20260919
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianMassBoundsAtom

/-!
# Exact half-space Gaussian mass split at the two-contact midpoint

At a positive contact separation the weighted nearest-contact Gaussian has two
literal half-space pieces.  This atom records the corresponding set-integral
identities and their whole-line recombination under the fixed-scale contact
bounds.  It is a fixed-scale identity; no moving-scale or NSR-S limit is
claimed.
-/

namespace VPSP.R4CoalescingVoronoiGaussianHalfspaceMassAtom

noncomputable section

open MeasureTheory Set
open VPSP.R4CoalescingVoronoiGaussianBranchAtom
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
open VPSP.R4BranchAdaptedNearestContactWeightAtom

/-- The left Voronoi half-space carries exactly the left contact Gaussian mass. -/
theorem setIntegral_weightedNearestGaussian_Iic_eq_left
    {ρ : ℝ → ℝ} {δ σ l : ℝ} (hl : 0 < l) :
    (∫ y in Iic (l / 2), weightedNearestGaussianEnvelope ρ δ σ l y) =
      ∫ y in Iic (l / 2), ρ 0 * gaussianProfile σ y := by
  apply setIntegral_congr_fun measurableSet_Iic
  intro y hy
  exact weightedNearestGaussian_eq_left_of_le_midpoint hl hy

/-- The right Voronoi half-space carries exactly the right contact Gaussian mass. -/
theorem setIntegral_weightedNearestGaussian_Ioi_eq_right
    {ρ : ℝ → ℝ} {δ σ l : ℝ} (hl : 0 < l) :
    (∫ y in Ioi (l / 2), weightedNearestGaussianEnvelope ρ δ σ l y) =
      ∫ y in Ioi (l / 2), ρ (δ * l) * gaussianProfile σ (y - l) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact weightedNearestGaussian_eq_right_of_midpoint_lt hl hy

/-- The two exact branch pieces recombine to the whole-line mass. -/
theorem integral_weightedNearestGaussian_eq_halfspace_sum
    {ρ : ℝ → ℝ} {δ σ l M : ℝ}
    (hσ : 0 < σ) (hl : 0 < l)
    (h0 : 0 ≤ ρ 0) (hlw : 0 ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) =
      (∫ y in Iic (l / 2), ρ 0 * gaussianProfile σ y) +
      (∫ y in Ioi (l / 2), ρ (δ * l) * gaussianProfile σ (y - l)) := by
  rw [← setIntegral_univ]
  rw [← Iic_union_Ioi]
  rw [setIntegral_union (Set.disjoint_left.2 (by
    intro y hy hyl
    change y ≤ l / 2 at hy
    change l / 2 < y at hyl
    exact (not_lt_of_ge hy) hyl)) measurableSet_Ioi]
  · rw [setIntegral_weightedNearestGaussian_Iic_eq_left hl,
      setIntegral_weightedNearestGaussian_Ioi_eq_right hl]
  · exact (integrable_weightedNearestGaussianEnvelope hσ h0 hlw h0M hlM).integrableOn
  · exact (integrable_weightedNearestGaussianEnvelope hσ h0 hlw h0M hlM).integrableOn

#print axioms setIntegral_weightedNearestGaussian_Iic_eq_left
#print axioms setIntegral_weightedNearestGaussian_Ioi_eq_right
#print axioms integral_weightedNearestGaussian_eq_halfspace_sum

end
end VPSP.R4CoalescingVoronoiGaussianHalfspaceMassAtom

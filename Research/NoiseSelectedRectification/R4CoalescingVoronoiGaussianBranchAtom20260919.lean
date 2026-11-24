import Research.NoiseSelectedRectification.R4CoalescingVoronoiHalfspaceAtom20260919
import Research.NoiseSelectedRectification.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
import Research.NoiseSelectedRectification.R4BranchAdaptedNearestContactWeightAtom

/-!
# Branchwise Gaussian formula at a positive two-contact separation

This is the direct integration interface for the midpoint Voronoi atom.  It
rewrites the nearest-contact Gaussian envelope, and its branch-adapted
weight, on each of the two exact half-spaces.  It is a pointwise statement;
no integral, normalization, or asymptotic conclusion is bundled in here.
-/

namespace VPSP.R4CoalescingVoronoiGaussianBranchAtom

noncomputable section

open VPSP.R4CoalescingVoronoiHalfspaceAtom
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
open VPSP.R4BranchAdaptedNearestContactWeightAtom

theorem midpoint_partition {l y : ℝ} : y ≤ l / 2 ∨ l / 2 < y := by
  exact le_or_gt y (l / 2)

theorem nearestGaussianEnvelope_eq_left_of_le_midpoint
    {σ l y : ℝ} (hl : 0 < l) (hy : y ≤ l / 2) :
    nearestGaussianEnvelope σ l y = gaussianProfile σ y := by
  have hdist : |y| ≤ |y - l| :=
    (left_branch_iff_halfspace hl).mpr hy
  unfold nearestGaussianEnvelope twoContactDistance
  rw [min_eq_left hdist]
  unfold gaussianProfile
  rw [sq_abs]

theorem nearestGaussianEnvelope_eq_right_of_midpoint_lt
    {σ l y : ℝ} (hl : 0 < l) (hy : l / 2 < y) :
    nearestGaussianEnvelope σ l y = gaussianProfile σ (y - l) := by
  have hdist : |y - l| < |y| :=
    (right_branch_iff_halfspace hl).mpr hy
  have hdist' : |y - l| ≤ |y| := le_of_lt hdist
  unfold nearestGaussianEnvelope twoContactDistance
  rw [min_eq_right hdist']
  unfold gaussianProfile
  rw [sq_abs]

theorem weightedNearestGaussian_eq_left_of_le_midpoint
    {ρ : ℝ → ℝ} {δ σ l y : ℝ} (hl : 0 < l) (hy : y ≤ l / 2) :
    nearestContactWeight ρ δ l y * nearestGaussianEnvelope σ l y =
      ρ 0 * gaussianProfile σ y := by
  have hdist : |y| ≤ |y - l| :=
    (left_branch_iff_halfspace hl).mpr hy
  rw [nearestContactWeight_eq_zero hdist,
    nearestGaussianEnvelope_eq_left_of_le_midpoint hl hy]

theorem weightedNearestGaussian_eq_right_of_midpoint_lt
    {ρ : ℝ → ℝ} {δ σ l y : ℝ} (hl : 0 < l) (hy : l / 2 < y) :
    nearestContactWeight ρ δ l y * nearestGaussianEnvelope σ l y =
      ρ (δ * l) * gaussianProfile σ (y - l) := by
  have hdist : |y - l| < |y| :=
    (right_branch_iff_halfspace hl).mpr hy
  rw [nearestContactWeight_eq_second hdist,
    nearestGaussianEnvelope_eq_right_of_midpoint_lt hl hy]

#print axioms midpoint_partition
#print axioms nearestGaussianEnvelope_eq_left_of_le_midpoint
#print axioms nearestGaussianEnvelope_eq_right_of_midpoint_lt
#print axioms weightedNearestGaussian_eq_left_of_le_midpoint
#print axioms weightedNearestGaussian_eq_right_of_midpoint_lt

end
end VPSP.R4CoalescingVoronoiGaussianBranchAtom

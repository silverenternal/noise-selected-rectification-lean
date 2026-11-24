import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedNormalizedL1_20260924
import Research.NoiseSelectedRectification.R4DensityHalfL1TV20260924

namespace VPSP.R4BranchAdaptedDensityTVBound20260924
noncomputable section
open MeasureTheory
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchAdaptedNormalizedL1_20260924
open VPSP.R4DensityHalfL1TV20260924
open VPSP.R4AllSeparationUniformRatio20260924
open VPSP.R4PositiveSeparationUniformRatio20260924

/-- The literal R4 normalized densities obey the manuscript-shaped
`θ/(1-θ)` bound for the explicit Lebesgue density half-L1 functional.
This does not identify that functional with setwise total variation. -/
theorem r4DensityTV_le_selected_theta
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ M : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hρ : Measurable ρ) (hbound : ∀ x : ℝ, ‖ρ x‖ ≤ M)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hδ : 0 ≤ δ) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L) (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α))
    (hmargin : 2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
      (largePositiveUniformConstant m n α) / ρ 0 < 1) :
    r4DensityTV
      (fun y : ℝ => (ρ (δ * y) * h m n L y) / (∫ z : ℝ, ρ (δ * z) * h m n L z))
      (fun y : ℝ => (nearestContactWeight ρ δ L y * h m n L y) /
        (∫ z : ℝ, nearestContactWeight ρ δ L z * h m n L z)) ≤
      (2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
        (largePositiveUniformConstant m n α) / ρ 0) /
        (1 - (2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
          (largePositiveUniformConstant m n α) / ρ 0)) := by
  exact r4DensityTV_le_theta_div_one_sub_theta
    (normalized_density_l1_le_selected_theta hm hn hρ hbound hholder hA hα hδ hρ0
      hτeq hτsmall hmargin)

#print axioms r4DensityTV_le_selected_theta
end
end VPSP.R4BranchAdaptedDensityTVBound20260924

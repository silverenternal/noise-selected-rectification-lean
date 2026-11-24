import Research.NoiseSelectedRectification.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom

/-!
# Exact fixed-scale masses for the two-contact Gaussian profiles

For a fixed positive scale, this records the exact Lebesgue mass supplied by
Mathlib's real Gaussian integral, together with its translation-invariant
two-contact sum.  It does not normalize a branch-adapted law, estimate the
nearest-contact envelope, or prove any limiting or manuscript statement.
-/

namespace VPSP.R4BranchAdaptedTwoContactGaussianExactMassAtom

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
open VPSP.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom

/-- Exact fixed-scale mass of the zero-contact Gaussian profile. -/
theorem integral_gaussianProfile {σ : ℝ} (hσ : 0 < σ) :
    (∫ y : ℝ, gaussianProfile σ y) = Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) := by
  have hdenom : 2 * σ ^ 2 ≠ 0 := by positivity
  convert integral_gaussian (1 / (2 * σ ^ 2)) using 1
  apply integral_congr_ae
  filter_upwards with y
  unfold gaussianProfile
  congr 1
  field_simp

/-- Translation does not change the exact fixed-scale profile mass. -/
theorem integral_gaussianProfile_sub {σ l : ℝ} (hσ : 0 < σ) :
    (∫ y : ℝ, gaussianProfile σ (y - l)) =
      Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) := by
  rw [integral_sub_right_eq_self]
  exact integral_gaussianProfile hσ

/-- Exact mass of the sum of the two literal contact Gaussian profiles. -/
theorem integral_twoContactGaussianSum {σ l : ℝ} (hσ : 0 < σ) :
    (∫ y : ℝ, gaussianProfile σ y + gaussianProfile σ (y - l)) =
      2 * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) := by
  rw [integral_add (integrable_gaussianProfile hσ) (integrable_gaussianProfile_sub hσ)]
  rw [integral_gaussianProfile hσ, integral_gaussianProfile_sub hσ]
  ring

#print axioms integral_gaussianProfile
#print axioms integral_gaussianProfile_sub
#print axioms integral_twoContactGaussianSum

end
end VPSP.R4BranchAdaptedTwoContactGaussianExactMassAtom

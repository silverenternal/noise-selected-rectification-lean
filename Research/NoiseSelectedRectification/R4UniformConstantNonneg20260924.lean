import Mathlib
import Research.NoiseSelectedRectification.R4PositiveSeparationUniformRatio20260924

/-!
# Nonnegativity of the R4 uniform display-(13)/(14) constants

This middleware records signs of the fixed constants introduced by the compact
and large-positive separation assemblies.  It does not strengthen any moment,
normalization, density, or total-variation conclusion.
-/

namespace VPSP.R4UniformConstantNonneg20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4CompactPositiveSeparationHLowerBound20260924
open VPSP.R4CompactSeparationEnvelopeIntegrability20260924
open VPSP.R4LargePositiveSeparationUniformRatio20260924
open VPSP.R4PositiveSeparationUniformRatio20260924

private lemma compactEnvelope_nonneg (m n : ℕ) (α y : ℝ) :
    0 ≤ compactEnvelope m n α y := by
  unfold compactEnvelope
  apply add_nonneg
  · apply add_nonneg
    · unfold compactMiddleEnvelope
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) α)
        (Set.indicator_nonneg (fun _ _ => by norm_num) y)
    · unfold compactLeftEnvelope
      exact Set.indicator_nonneg (fun z _ => by
        exact mul_nonneg (Real.rpow_nonneg (abs_nonneg z) α) (Real.exp_nonneg _)) y
  · unfold compactRightEnvelope
    exact Set.indicator_nonneg (fun z _ => by
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg z) α) (Real.exp_nonneg _)) y

/-- The compact-separation quotient constant is nonnegative. -/
theorem compactPositiveUniformConstant_nonneg (m n : ℕ) (α : ℝ) :
    0 ≤ compactPositiveUniformConstant m n α := by
  unfold compactPositiveUniformConstant
  exact div_nonneg (integral_nonneg fun y => compactEnvelope_nonneg m n α y)
    (compactHFloor_pos n).le

/-- The large-positive-separation profile/root quotient constant is nonnegative. -/
theorem largePositiveUniformConstant_nonneg (m n : ℕ) (α : ℝ) :
    0 ≤ largePositiveUniformConstant m n α := by
  unfold largePositiveUniformConstant
  exact add_nonneg
    (div_nonneg (leftProfileConstant_nonneg m n α) (leftRootConstant_pos n).le)
    (div_nonneg (rightProfileConstant_nonneg m n α) (rightRootConstant_pos m).le)

/-- The all-separation constant used by the R4 assemblies is nonnegative. -/
theorem allSeparationUniformConstant_nonneg (m n : ℕ) (α : ℝ) :
    0 ≤ max (compactPositiveUniformConstant m n α)
      (largePositiveUniformConstant m n α) :=
  le_max_of_le_left (compactPositiveUniformConstant_nonneg m n α)

#print axioms compactPositiveUniformConstant_nonneg
#print axioms largePositiveUniformConstant_nonneg
#print axioms allSeparationUniformConstant_nonneg

end
end VPSP.R4UniformConstantNonneg20260924

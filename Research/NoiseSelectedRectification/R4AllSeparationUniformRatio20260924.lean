import Mathlib
import Research.NoiseSelectedRectification.R4PositiveSeparationUniformRatio20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedKernelNegativeReflection20260924

/-!
# All-separation uniform ratio assembly for the R4 kernel

The negative branch is reduced by an exact Lebesgue-negation reflection of
both the literal weighted numerator and normalizer.  This establishes the
all-real-separation version of the project R4 ratio middleware only.
-/

namespace VPSP.R4AllSeparationUniformRatio20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924
open VPSP.R4PositiveSeparationUniformRatio20260924
open VPSP.R4CompactPositiveSeparationHLowerBound20260924
open VPSP.R4FixedLNormalizedWeightedMomentEnvelope20260924
open VPSP.R4BranchAdaptedAlgebraicKernelReflection20260924
open VPSP.R4BranchAdaptedWeightedKernelNegativeReflection20260924

/-- The literal normalizer is strictly positive at every real separation.
The compact route includes `L=0`; the reflection branch changes neither
contact order nor measure. -/
theorem H_pos_allSeparation {m n : ℕ} {L : ℝ} (hm : 0 < m) (hn : 0 < n) :
    0 < H m n L := by
  have hnonneg : ∀ {t : ℝ}, 0 ≤ t → 0 < H m n t := by
    intro t ht
    rcases le_total t 2 with hcompact | hlarge
    · exact (compactHFloor_pos n).trans_le (compactHFloor_le_H hm hn ht hcompact)
    · exact H_pos hm hn hlarge
  by_cases hL : 0 ≤ L
  · exact hnonneg hL
  · have hneg : 0 ≤ -L := by linarith
    have hreflect : H m n L = H m n (-L) := by
      simpa only [H] using (integral_h_reflect m n L).symm
    rw [hreflect]
    exact hnonneg hneg

#print axioms H_pos_allSeparation

/-- The positive-case constant is uniform over both signs of the separation,
because the exact reflection preserves the numerator and normalizer. -/
theorem normalized_twoContactDistance_rpow_mul_h_le_allSeparationUniformConstant
    {m n : ℕ} {α L : ℝ} (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α) :
    (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) / H m n L ≤
      max (compactPositiveUniformConstant m n α)
        (largePositiveUniformConstant m n α) := by
  by_cases hL : 0 ≤ L
  · exact normalized_twoContactDistance_rpow_mul_h_le_positiveUniformConstant
      hm hn hα hL
  · have hneg : 0 ≤ -L := by linarith
    have hpositive := normalized_twoContactDistance_rpow_mul_h_le_positiveUniformConstant
      (m := m) (n := n) (α := α) (L := -L) hm hn hα hneg
    have hnum :
        (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) =
          ∫ y : ℝ, twoContactDistance (-L) y ^ α * h m n (-L) y := by
      simpa only [weightedKernel] using
        (integral_weightedKernel_neg_reflect m n L α).symm
    have hnormalizer : H m n L = H m n (-L) := by
      simpa only [H] using (integral_h_reflect m n L).symm
    rw [hnum, hnormalizer]
    exact hpositive

#print axioms normalized_twoContactDistance_rpow_mul_h_le_allSeparationUniformConstant
/-- The display-(13)-shaped unnormalised inequality for the literal R4
algebraic kernel.  This is obtained by multiplying the all-separation ratio
only by the separately established positive normalizer. -/
theorem integral_twoContactDistance_rpow_mul_h_le_allSeparationUniformConstant_mul_H
    {m n : ℕ} {α L : ℝ} (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α) :
    (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) ≤
      max (compactPositiveUniformConstant m n α)
        (largePositiveUniformConstant m n α) * H m n L := by
  exact (div_le_iff₀ (H_pos_allSeparation hm hn)).mp
    (normalized_twoContactDistance_rpow_mul_h_le_allSeparationUniformConstant hm hn hα)

#print axioms integral_twoContactDistance_rpow_mul_h_le_allSeparationUniformConstant_mul_H

end

end VPSP.R4AllSeparationUniformRatio20260924

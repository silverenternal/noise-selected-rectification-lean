import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedKernelIntegrability20260924
import Research.NoiseSelectedRectification.R4CompactEnvelopeDomination20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedKernelNegativeReflection20260924

/-!
# All-separation integrability of the literal R4 weighted kernel
-/
namespace VPSP.R4AllSeparationWeightedKernelIntegrability20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedWeightedKernelIntegrability20260924
open VPSP.R4CompactEnvelopeDomination20260924
open VPSP.R4BranchAdaptedAlgebraicKernelReflection20260924
open VPSP.R4BranchAdaptedWeightedKernelNegativeReflection20260924

/-- The literal nearest-contact weighted kernel is integrable at every real
separation. The zero case is handled without a scale; negative separations
are transported by measure-preserving negation. -/
theorem integrable_twoContactDistance_rpow_mul_h_allSeparation
    {m n : ℕ} {α L : ℝ} (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α) :
    Integrable (fun y : ℝ => twoContactDistance L y ^ α * h m n L y) volume := by
  by_cases hpos : 0 < L
  · exact integrable_twoContactDistance_rpow_mul_h hpos hm hn hα
  by_cases hzero : L = 0
  · subst L
    have habs := integrable_abs_rpow_mul_h_of_compact_separation
      (m := m) (n := n) (α := α) (L := 0) hm hn hα le_rfl (by norm_num)
    convert habs using 1
    funext y
    unfold twoContactDistance
    rw [sub_zero, min_self]
  · have hLneg : L < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hzero
    have hneg : 0 < -L := by linarith
    have hbase := integrable_twoContactDistance_rpow_mul_h hneg hm hn hα
    have hcomp := h_neg_measurePreserving.integrable_comp_of_integrable hbase
    apply hcomp.congr
    filter_upwards with y
    change weightedKernel m n (-L) α (-y) = weightedKernel m n L α y
    exact weightedKernel_neg_reflect m n L α y

#print axioms integrable_twoContactDistance_rpow_mul_h_allSeparation

end
end VPSP.R4AllSeparationWeightedKernelIntegrability20260924

import Mathlib
import Research.NoiseSelectedRectification.R4WeightedNumeratorEnvelope20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedFixedWeightedProfileFullLineMoment20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedTwoRootHLowerBoundAtom20260924

/-!
# Fixed-separation normalized weighted-moment envelope for the R4 kernel

At one fixed separation, the weighted numerator is bounded by the two
full-line fixed-profile moments and the normalizer is bounded below by the
two-root floor.  This is only a fixed-`L` ratio envelope.
-/

namespace VPSP.R4FixedLNormalizedWeightedMomentEnvelope20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924
open VPSP.R4BranchAdaptedRightHalflineIntegralAtom20260924
open VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924
open VPSP.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924
open VPSP.R4BranchAdaptedRightWeightedTransformedProfileIntegrabilityAtom20260924
open VPSP.R4BranchAdaptedFixedWeightedProfileFullLineMoment20260924
open VPSP.R4WeightedNumeratorEnvelope20260924
open VPSP.R4BranchAdaptedLeftRootNeighborhoodAtom20260924
open VPSP.R4BranchAdaptedRightRootNeighborhoodAtom20260924
open VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924

/-- The explicit two-root floor for the fixed R4 normalizer. -/
def twoRootFloor (m n : ℕ) (L : ℝ) : ℝ :=
  Real.exp (-((3 / 2 : ℝ) ^ (2 * n)) / 2) * (2 * leftRootRadius m n L) +
    Real.exp (-((3 / 2 : ℝ) ^ (2 * m)) / 2) * (2 * rightRootRadius m n L)

/-- The two-root floor is strictly positive at every admissible fixed
separation. -/
theorem twoRootFloor_pos {m n : ℕ} {L : ℝ}
    (_hm : 0 < m) (_hn : 0 < n) (hL : 2 ≤ L) :
    0 < twoRootFloor m n L := by
  unfold twoRootFloor
  have hLpos : 0 < L := by linarith
  have hleft : 0 < leftRootRadius m n L := leftRootRadius_pos hLpos
  have hright : 0 < rightRootRadius m n L := rightRootRadius_pos hLpos
  positivity

/-- The literal normalizer is strictly positive, as certified by its
positive two-root floor. -/
theorem H_pos {m n : ℕ} {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 2 ≤ L) :
    0 < H m n L := by
  have hfloor : twoRootFloor m n L ≤ H m n L := by
    simpa only [twoRootFloor] using twoRoot_H_lower hm hn hL
  exact (twoRootFloor_pos hm hn hL).trans_le hfloor

/-- The fixed-L weighted numerator is bounded by the full moments of the
two transported profiles, retaining their exact dilation factors. -/
theorem weightedNumerator_le_fullProfileEnvelope {m n : ℕ} {α L : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α) :
    (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) ≤
      ((leftPowerScale L m n)⁻¹ * (leftPowerScale L m n)⁻¹ ^ α *
        ∫ u : ℝ, leftWeightedTransformedProfile m n α u) +
      ((rightPowerScale L m n)⁻¹ * (rightPowerScale L m n)⁻¹ ^ α *
        ∫ u : ℝ, rightWeightedTransformedProfile m n α u) := by
  have hbase := integral_nearestContact_rpow_mul_h_le_weightedProfileEnvelope
    (m := m) (n := n) (α := α) hL hm hn hα
  apply hbase.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left
      (integral_Iic_leftWeightedTransformedProfile_le_full hm hα)
    exact mul_nonneg (inv_nonneg.mpr (leftPowerScale_pos hL).le)
      (Real.rpow_nonneg (inv_nonneg.mpr (leftPowerScale_pos hL).le) α)
  · apply mul_le_mul_of_nonneg_left
      (integral_Ici_rightWeightedTransformedProfile_le_full hn hα)
    exact mul_nonneg (inv_nonneg.mpr (rightPowerScale_pos hL).le)
      (Real.rpow_nonneg (inv_nonneg.mpr (rightPowerScale_pos hL).le) α)

/-- At a fixed admissible separation, the normalized weighted moment is at
most the full-profile numerator envelope divided by the explicit positive
two-root floor. -/
theorem normalized_weightedMoment_le_twoRootFloor_ratio {m n : ℕ} {α L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 2 ≤ L) (hα : 0 ≤ α) :
    (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) / H m n L ≤
      (((leftPowerScale L m n)⁻¹ * (leftPowerScale L m n)⁻¹ ^ α *
          ∫ u : ℝ, leftWeightedTransformedProfile m n α u) +
        ((rightPowerScale L m n)⁻¹ * (rightPowerScale L m n)⁻¹ ^ α *
          ∫ u : ℝ, rightWeightedTransformedProfile m n α u)) /
        twoRootFloor m n L := by
  have hLpos : 0 < L := by linarith
  have hnum := weightedNumerator_le_fullProfileEnvelope
    (m := m) (n := n) (α := α) hLpos hm hn hα
  have hfloor : twoRootFloor m n L ≤ H m n L := by
    simpa only [twoRootFloor] using twoRoot_H_lower hm hn hL
  have hD : 0 < twoRootFloor m n L := twoRootFloor_pos hm hn hL
  have hH : 0 < H m n L := H_pos hm hn hL
  have hbound_nonneg : 0 ≤
      ((leftPowerScale L m n)⁻¹ * (leftPowerScale L m n)⁻¹ ^ α *
        ∫ u : ℝ, leftWeightedTransformedProfile m n α u) +
      ((rightPowerScale L m n)⁻¹ * (rightPowerScale L m n)⁻¹ ^ α *
        ∫ u : ℝ, rightWeightedTransformedProfile m n α u) := by
    apply add_nonneg
    · apply mul_nonneg
      · exact mul_nonneg (inv_nonneg.mpr (leftPowerScale_pos hLpos).le)
          (Real.rpow_nonneg (inv_nonneg.mpr (leftPowerScale_pos hLpos).le) α)
      · exact integral_nonneg_of_ae
          (ae_of_all volume fun u => by
            unfold leftWeightedTransformedProfile leftTransformedMajorant
            positivity)
    · apply mul_nonneg
      · exact mul_nonneg (inv_nonneg.mpr (rightPowerScale_pos hLpos).le)
          (Real.rpow_nonneg (inv_nonneg.mpr (rightPowerScale_pos hLpos).le) α)
      · exact integral_nonneg_of_ae
          (ae_of_all volume fun u => by
            unfold rightWeightedTransformedProfile
            positivity)
  exact (div_le_div_of_nonneg_right hnum hH.le).trans
    (div_le_div_of_nonneg_left hbound_nonneg hD hfloor)

#print axioms twoRootFloor_pos
#print axioms H_pos
#print axioms weightedNumerator_le_fullProfileEnvelope
#print axioms normalized_weightedMoment_le_twoRootFloor_ratio

end

end VPSP.R4FixedLNormalizedWeightedMomentEnvelope20260924

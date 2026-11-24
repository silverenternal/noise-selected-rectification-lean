import Research.NoiseSelectedRectification.N1AffineClosedGridGqBudget20260924
import Research.NoiseSelectedRectification.N1AffineIntrinsicMeasureFinitenessFromBudget20260924

/-!
# Affine literal budget to cross-indexed finite charge

This composes three registered affine facts with one fixed skeleton and datum:
the literal global closed-grid `G_q` budget, finite intrinsic measure of the
literal zero fibre, and the one-time cross-indexed actual-image charge
consumer.  Its conclusion is only finiteness of the source-side weighted
`H¹` series.  It provides no ambient tube, coarea, tail, posterior, or
selection result.
-/

namespace VPSP.N1AffineBudgetFiniteChargeComposition20260924

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSCanonicalSliceChargeAreaLowerBound20260921
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.N1AffineCrossIndexedOneTimeFiniteCharge20260924
open VPSP.N1AffineIntrinsicMeasureFinitenessFromBudget20260924
open VPSP.N1AffineClosedGridGqBudget20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924

noncomputable section

/-- The affine literal global `G_q` budget makes the complete actual
cross-indexed source weighted zero-slice area finite.  Every occurrence uses
the same affine skeleton, clean-compatibility witness, dimension function,
and zero fibre. -/
theorem tsum_affineJointImage_weightedArea_lt_top_of_affine_closedGridBudget
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (c : ℕ → ℝ≥0∞)
    (hfloor : ∀ i, ∀ z ∈ A.allocation.floorDomain i, c i ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z))
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (∑' p : ℕ × ℕ, c p.1 * Measure.euclideanHausdorffMeasure 1
      (affineJointImage A hnonescape hne p)) < ∞ := by
  apply tsum_affineJointImage_weightedArea_lt_top_of_intrinsicMeasure_lt_top
    q A c hfloor hnonescape hne
  exact intrinsicMeasure_zeroFibre_lt_top_of_affine_closedGridBudget q
    (affineSheet_hasClosedGridIntrinsicGqBudget q)

end
end VPSP.N1AffineBudgetFiniteChargeComposition20260924

#print axioms
  VPSP.N1AffineBudgetFiniteChargeComposition20260924.tsum_affineJointImage_weightedArea_lt_top_of_affine_closedGridBudget

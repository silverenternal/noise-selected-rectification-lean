import Research.NoiseSelectedRectification.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924

/-!
# Affine cross-indexed one-time finite intrinsic charge

The preceding one-time image reassembly bounds the full cross-indexed
zero-slice weighted area by one literal intrinsic measure.  This atom records
the exact finite-budget consumer: if that *same* zero-fibre intrinsic measure
is finite, then the entire `(anchored, canonical)` weighted area sum is
finite.  It is still a zero-fibre accounting statement.  It contains no
ambient normal tube, coarea, selected-source change of variables, tail, or
posterior conclusion.
-/

namespace VPSP.N1AffineCrossIndexedOneTimeFiniteCharge20260924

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
open VPSP.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- A finite intrinsic measure of the literal zero fibre controls the complete
cross-indexed source weighted-area series exactly through its one-time actual
image reassembly.  The finiteness premise is intentionally explicit: local
compact-cell finiteness alone does not provide it. -/
theorem tsum_affineJointImage_weightedArea_lt_top_of_intrinsicMeasure_lt_top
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
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (hfinite : intrinsicMeasure q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
      affineSheetNSRSSkeleton.zeroFibre < ∞) :
    (∑' p : ℕ × ℕ, c p.1 * Measure.euclideanHausdorffMeasure 1
      (affineJointImage A hnonescape hne p)) < ∞ := by
  exact lt_of_le_of_lt
    (tsum_affineJointImage_weightedArea_le_intrinsicMeasure_zeroFibre q A c hfloor
      hnonescape hne)
    hfinite

end
end VPSP.N1AffineCrossIndexedOneTimeFiniteCharge20260924

#print axioms
  VPSP.N1AffineCrossIndexedOneTimeFiniteCharge20260924.tsum_affineJointImage_weightedArea_lt_top_of_intrinsicMeasure_lt_top

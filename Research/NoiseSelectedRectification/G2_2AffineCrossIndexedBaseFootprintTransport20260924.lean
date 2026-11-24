import Research.NoiseSelectedRectification.N1AffineCrossIndexedSliceCharge20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareCanonicalFootprint20260924
import Research.NoiseSelectedRectification.G1_2AffineCrossIndexedOneTimeImageReassembly20260924

/-!
# Affine same-child base-footprint to cross-image transport

This is the narrow composition point between a selected affine physical
cell's derivative-kernel footprint and the already checked cross-indexed
zero-slice charge.  It deliberately requires the weighted base-footprint to
cross-image inequality as an explicit premise: the selected-square coordinate
footprint and its frozen RN/product transport do not provide that inequality.

Consequently this atom registers the exact consumer-facing shape of a future
same-child realization without identifying a raw rectangle, a global chart
pullback, or an arbitrary anchored cell with a canonical allocated child.
-/

namespace VPSP.G2_2AffineCrossIndexedBaseFootprintTransport20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.N1AffineCrossIndexedSliceCharge20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A weighted derivative-kernel base footprint may be charged to the exact
canonical child retained by an affine `(anchored index, canonical index)`
cross-image, provided its mass has already been transported to that *same*
cross-image.  This theorem performs no set, allocation, density, or measure
identification itself. -/
theorem affineSelected_baseFootprint_le_sameCanonical_sliceCharge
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
    (x : affineSheetPlaneStratum ()) (cell : Set Plane) (i k : ℕ)
    (baseWeight : SourceTangent affineSheetNSRSSkeleton (x : Plane) → ℝ≥0∞)
    (hbase_to_joint :
      ∫⁻ t in canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell,
          baseWeight t ∂volume ≤
        c i * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne (i, k))) :
    ∫⁻ t in canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell,
        baseWeight t ∂volume ≤
      sliceCharge q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
        affineSheetStratumDim k := by
  exact hbase_to_joint.trans
    (affineJointCell_area_le_sameCanonical_sliceCharge q A c hfloor hnonescape hne i k)

end
end VPSP.G2_2AffineCrossIndexedBaseFootprintTransport20260924

#print axioms VPSP.G2_2AffineCrossIndexedBaseFootprintTransport20260924.affineSelected_baseFootprint_le_sameCanonical_sliceCharge

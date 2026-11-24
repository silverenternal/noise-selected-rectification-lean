import Research.NoiseSelectedRectification.G2_2AffineCrossIndexedBaseFootprintTransport20260924
import Research.NoiseSelectedRectification.G1_2AffineCrossIndexedOneTimeImageReassembly20260924

/-!
# Affine base-footprint area-to-charge middleware

The selected affine normal-tube route previously exposed its whole weighted
base integral comparison as one premise.  This file separates the analytic
part which is already formal: a pointwise coefficient bound and an unweighted
area comparison imply the required weighted comparison.  It then feeds that
comparison to the existing same-child cross-indexed `sliceCharge` theorem.

The unweighted comparison between the derivative-kernel footprint and the
literal ambient cross-image remains an explicit geometric premise.  No map or
measure identification between those differently typed sets is asserted.
-/

namespace VPSP.G2_2AffineBaseFootprintAreaChargeMiddleware20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2AffineCrossIndexedBaseFootprintTransport20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- On the exact selected derivative-kernel footprint, a pointwise coefficient
bound and an unweighted area comparison give the weighted comparison required
by the same-child charge consumer.  The two measures remain on their literal
types: `volume` on the tangent subtype and ambient `H¹` on `Plane`. -/
theorem lintegral_affineSelected_baseFootprint_le_crossImage_of_area
    (x : affineSheetPlaneStratum ()) (cell : Set Plane)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (i k : ℕ) (ci : ℝ≥0∞)
    (baseWeight : SourceTangent affineSheetNSRSSkeleton (x : Plane) → ℝ≥0∞)
    (hweight : ∀ t ∈ canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell,
      baseWeight t ≤ ci)
    (harea : volume (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell) ≤
      Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne (i, k))) :
    ∫⁻ t in canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell,
        baseWeight t ∂volume ≤
      ci * Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne (i, k)) := by
  calc
    ∫⁻ t in canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell,
        baseWeight t ∂volume ≤
        ∫⁻ _t in canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell,
          ci ∂volume := by
      exact setLIntegral_mono measurable_const fun t ht => hweight t ht
    _ = ci * volume (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell) := by
      exact setLIntegral_const _ _
    _ ≤ ci * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne (i, k)) :=
      mul_le_mul_right harea ci

/-- Consumer-facing composition with the literal affine cross-indexed
`sliceCharge`.  The same `A`, `hnonescape`, `hne`, `i`, and `k` occur in the
area premise, the cross-image, and the final canonical child. -/
theorem affineSelected_baseFootprint_le_sameCanonical_sliceCharge_of_area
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
    (hweight : ∀ t ∈ canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell,
      baseWeight t ≤ c i)
    (harea : volume (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell) ≤
      Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne (i, k))) :
    ∫⁻ t in canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell,
        baseWeight t ∂volume ≤
      sliceCharge q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
        affineSheetStratumDim k := by
  apply affineSelected_baseFootprint_le_sameCanonical_sliceCharge q A c hfloor
    hnonescape hne x cell i k baseWeight
  exact lintegral_affineSelected_baseFootprint_le_crossImage_of_area x cell A
    hnonescape hne i k (c i) baseWeight hweight harea

end
end VPSP.G2_2AffineBaseFootprintAreaChargeMiddleware20260924

#print axioms VPSP.G2_2AffineBaseFootprintAreaChargeMiddleware20260924.lintegral_affineSelected_baseFootprint_le_crossImage_of_area
#print axioms VPSP.G2_2AffineBaseFootprintAreaChargeMiddleware20260924.affineSelected_baseFootprint_le_sameCanonical_sliceCharge_of_area

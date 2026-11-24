import Research.NoiseSelectedRectification.G1_2AffineJointCanonicalChildBridge20260924
import Research.NoiseSelectedRectification.G2_2AffineSheetCanonicalLabelDimension20260924
import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceChargeAreaLowerBound20260921

/-!
# Affine cross-indexed source slice-charge transport

The canonical allocation need not put one whole anchored slice cell into one
canonical child.  Its actual intersection refinement does, however, put every
`(anchored index, canonical index)` image into that one literal child.  This
atom transports the already constructed affine `G_q` density floor across
that exact cross-indexed incidence and charges the resulting source-side
Hausdorff area to that child.

This is a zero-slice statement only.  It gives no ambient normal-tube COV,
physical-cell mass bound, frozen-Haar identity, tail estimate, posterior, or
global coarea conclusion.
-/

namespace VPSP.N1AffineCrossIndexedSliceCharge20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSCanonicalSliceChargeAreaLowerBound20260921
open VPSP.P2NSRSClosedGridTaylor VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Each cross-indexed affine zero-slice image is charged to the *retained*
literal canonical child.  The coefficient is any supplied floor on the whole
anchored image, so the result remains valid even when one anchored cell meets
infinitely many canonical children. -/
theorem affineJointCell_area_le_sameCanonical_sliceCharge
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
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i k : ℕ) :
    c i * Measure.euclideanHausdorffMeasure 1
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
        affineJointCell A (affineCanonicalChild hnonescape hne) i k) ≤
      sliceCharge q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
        affineSheetStratumDim k := by
  apply ennreal_mul_actualSliceArea_le_sliceCharge q affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
    affineSheetStratumDim k 1
    (actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) ''
      affineJointCell A (affineCanonicalChild hnonescape hne) i k)
  · rw [affineJointCell_image_eq_anchoredImage_inter_canonicalChild A hnonescape hne i k]
    exact inter_subset_right
  · intro z hz
    apply hfloor i z
    apply A.allocation.slice_image_subset_floor i
    rw [affineJointCell_image_eq_anchoredImage_inter_canonicalChild A hnonescape hne i k] at hz
    exact hz.1
  · exact affineSheet_canonicalAllocationLabel_dimension
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k
  · rfl

end
end VPSP.N1AffineCrossIndexedSliceCharge20260924

#print axioms VPSP.N1AffineCrossIndexedSliceCharge20260924.affineJointCell_area_le_sameCanonical_sliceCharge

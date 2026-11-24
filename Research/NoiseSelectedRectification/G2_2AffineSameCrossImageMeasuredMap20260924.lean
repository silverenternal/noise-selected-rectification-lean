import Research.NoiseSelectedRectification.G2_2AffineBaseFootprintAreaChargeMiddleware20260924

/-!
# Affine same-cross-image measured-map middleware

The affine base-footprint area consumer leaves its unweighted comparison as a
premise.  This file closes the preceding map/incidence atom.  If the literal
base footprint at anchored centre `i` lies in the literal cross-cell `(i,k)`,
then the already retained actual zero-slice is measurable on that footprint
and maps it into the same ambient cross-image `(i,k)`.

The incidence premise is not discarded: the current allocation API does not
relate an independently supplied ambient `cell` to one labelled cross-cell.
No area inequality or unit-Jacobian statement is asserted here.
-/

namespace VPSP.G2_2AffineSameCrossImageMeasuredMap20260924

open Set MeasureTheory Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Same-centre and same-child incidence lets the allocation's retained
continuity produce a measurable map on the exact derivative-kernel base
footprint. -/
theorem aemeasurable_actualZeroSlice_restrict_baseFootprint_of_subset_affineJointCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (cell : Set Plane) (i k : ℕ)
    (hmeas : MeasurableSet (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) cell))
    (hinc : canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) cell ⊆
        affineJointCell A (affineCanonicalChild hnonescape hne) i k) :
    AEMeasurable
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane))
      (volume.restrict (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell)) := by
  exact ((A.continuousOn_actualZeroSlice i).mono
    (hinc.trans inter_subset_left)).aemeasurable hmeas

/-- Under the same literal incidence premise, the exact actual-zero-slice map
sends the footprint into the ambient cross-image with the same `(i,k)`.
There is no whole-fibre or selected-child substitution. -/
theorem actualZeroSlice_image_baseFootprint_subset_same_affineJointImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (cell : Set Plane) (i k : ℕ)
    (hinc : canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) cell ⊆
        affineJointCell A (affineCanonicalChild hnonescape hne) i k) :
    actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
      affineJointImage A hnonescape hne (i, k) := by
  exact image_mono hinc

/-- A measure-map domination for the exact same slice, footprint, and
cross-image implies the unweighted area premise consumed downstream.  This
keeps the missing geometric content in a standard typed form and performs no
change of centre, child, source measure, or target measure. -/
theorem volume_baseFootprint_le_same_affineJointImage_of_map_le
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (cell : Set Plane) (i k : ℕ)
    (hmeas : MeasurableSet (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) cell))
    (hinc : canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) cell ⊆
        affineJointCell A (affineCanonicalChild hnonescape hne) i k)
    (hmap : Measure.map
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane))
      (volume.restrict (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell)) ≤
      (Measure.euclideanHausdorffMeasure 1).restrict
        (affineJointImage A hnonescape hne (i, k))) :
    volume (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) cell) ≤
      Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne (i, k)) := by
  let F := canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (A.allocation.anchored.center i : Plane) cell
  let f := actualZeroSlice affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (A.allocation.anchored.center i : Plane)
  have hf : AEMeasurable f (volume.restrict F) :=
    aemeasurable_actualZeroSlice_restrict_baseFootprint_of_subset_affineJointCell
      A hnonescape hne cell i k hmeas hinc
  calc
    volume F = (volume.restrict F) Set.univ := by simp [F]
    _ = Measure.map f (volume.restrict F) Set.univ := by
      rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]
      simp
    _ ≤ ((Measure.euclideanHausdorffMeasure 1).restrict
        (affineJointImage A hnonescape hne (i, k))) Set.univ := hmap Set.univ
    _ = Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne (i, k)) := by simp

end
end VPSP.G2_2AffineSameCrossImageMeasuredMap20260924

#print axioms VPSP.G2_2AffineSameCrossImageMeasuredMap20260924.aemeasurable_actualZeroSlice_restrict_baseFootprint_of_subset_affineJointCell
#print axioms VPSP.G2_2AffineSameCrossImageMeasuredMap20260924.actualZeroSlice_image_baseFootprint_subset_same_affineJointImage
#print axioms VPSP.G2_2AffineSameCrossImageMeasuredMap20260924.volume_baseFootprint_le_same_affineJointImage_of_map_le

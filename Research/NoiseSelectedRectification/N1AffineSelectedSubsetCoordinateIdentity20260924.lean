import Research.NoiseSelectedRectification.N1AffineLiveMeasureCOVSubsetInterface20260924
import Research.NoiseSelectedRectification.G2_2CanonicalEuclideanCoordinateIdentification20260921

/-!
# Exact coordinate identity for selected measurable subcells

Intersecting an actual aligned physical cell with the preimage of a selected
product set produces exactly the intersection of the original canonical
coordinate cell with that selected set.  This is the set-level middleware
needed before inheriting integrability and rerunning inverse COV subsetwise.
-/

namespace VPSP.N1AffineSelectedSubsetCoordinateIdentity20260924

open Set MeasureTheory
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921
open VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The physical part of `P.cell` selected by one product-coordinate set. -/
def affineAlignedPhysicalSubset
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (S : Set (AffineAlignedSelectedProductSpace P)) : Set Plane :=
  P.cell ∩ affineAlignedPhysicalToSelectedProduct P ⁻¹' S

theorem affineAlignedPhysicalSubset_subset_cell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (S : Set (AffineAlignedSelectedProductSpace P)) :
    affineAlignedPhysicalSubset P S ⊆ P.cell :=
  inter_subset_left

theorem measurableSet_affineAlignedPhysicalSubset
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {S : Set (AffineAlignedSelectedProductSpace P)}
    (hmap : Measurable (affineAlignedPhysicalToSelectedProduct P))
    (hS : MeasurableSet S) :
    MeasurableSet (affineAlignedPhysicalSubset P S) := by
  exact P.cell_measurable.inter (hS.preimage hmap)

/-- Any pointwise window condition on the original cell restricts to the
selected physical subcell without changing its predicate. -/
theorem affineAlignedPhysicalSubset_inherits
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (S : Set (AffineAlignedSelectedProductSpace P))
    {Q : Plane → Prop} (hQ : ∀ z ∈ P.cell, Q z) :
    ∀ z ∈ affineAlignedPhysicalSubset P S, Q z := by
  intro z hz
  exact hQ z hz.1

/-- The canonical coordinate representative of the selected physical subcell
is literally the original selected product cell intersected with `S`. -/
theorem canonicalOwnedCoordinateSubcell_affineAlignedPhysicalSubset
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (S : Set (AffineAlignedSelectedProductSpace P)) :
    canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane)
        (affineAlignedPhysicalSubset P S) =
      affineAlignedSelectedProductCell P ∩ S := by
  let f := rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (P.R.A.allocation.anchored.center 0 : Plane)
  have hleft := canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (P.R.A.allocation.anchored.center 0 : Plane)
    (affineAlignedPhysicalSubset P S)
  have hright := canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (P.R.A.allocation.anchored.center 0 : Plane) P.cell
  have himage : f '' (P.cell ∩ f ⁻¹' S) = f '' P.cell ∩ S := by
    ext p
    constructor
    · rintro ⟨z, ⟨hzcell, hzS⟩, rfl⟩
      exact ⟨⟨z, hzcell, rfl⟩, hzS⟩
    · rintro ⟨⟨z, hzcell, rfl⟩, hzS⟩
      exact ⟨z, ⟨hzcell, hzS⟩, rfl⟩
  calc
    canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane)
        (affineAlignedPhysicalSubset P S) =
      f '' (P.cell ∩ f ⁻¹' S) := by
        simpa only [f, affineAlignedPhysicalSubset,
          affineAlignedPhysicalToSelectedProduct] using hleft
    _ = f '' P.cell ∩ S := himage
    _ = affineAlignedSelectedProductCell P ∩ S := by
      exact congrArg (fun C => C ∩ S) (by simpa only [f] using hright.symm)

end
end VPSP.N1AffineSelectedSubsetCoordinateIdentity20260924

#print axioms VPSP.N1AffineSelectedSubsetCoordinateIdentity20260924.affineAlignedPhysicalSubset_subset_cell
#print axioms VPSP.N1AffineSelectedSubsetCoordinateIdentity20260924.measurableSet_affineAlignedPhysicalSubset
#print axioms VPSP.N1AffineSelectedSubsetCoordinateIdentity20260924.canonicalOwnedCoordinateSubcell_affineAlignedPhysicalSubset

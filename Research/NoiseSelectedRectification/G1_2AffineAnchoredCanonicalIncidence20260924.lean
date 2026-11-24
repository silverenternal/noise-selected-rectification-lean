import Research.NoiseSelectedRectification.G1_2AffineContinuousJointRefinementInterface20260924
import Research.NoiseSelectedRectification.P2NSRSCanonicalPhysicalRegion

/-!
# Affine anchored-slice / canonical-region incidence

The anchored affine allocation already realizes each of its tangent images as
an ambient cell intersected with the literal zero fibre.  Since the literal
zero fibre lies in the geometry-derived canonical physical region, every
actual anchored slice image lies in that region.  This is an incidence bridge,
not an identification with the canonical countable allocation and not a
selected strict-IFT source-containment statement.

It deliberately supplies neither `sliceCharge`, frozen-Haar transport,
canonical nonescape, nor a posterior conclusion.
-/

namespace VPSP.G1_2AffineAnchoredCanonicalIncidence20260924

open Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Every tangent image returned by the actual affine anchored allocation is
inside the project-defined canonical physical region.  The proof uses only
its exact zero-fibre image equation; it does not say that the ambient cell,
or a strict-IFT chart source, lies in that region. -/
theorem affineSliceImage_subset_canonicalPhysicalRegion
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) :
    actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) ''
        A.allocation.anchored.tangentCell i ⊆
      canonicalPhysicalRegion affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership := by
  rw [A.allocation.anchored.slice_image_eq i]
  intro z hz
  exact zeroFibre_subset_canonicalPhysicalRegion affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hz.2

/-- Equivalently, the whole returned tangent cell belongs to the preimage of
the canonical physical region under its own actual zero-slice map.  This is
the exact coverage premise used by fixed-cell joint refinement. -/
theorem affineTangentCell_subset_preimage_canonicalPhysicalRegion
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) :
    A.allocation.anchored.tangentCell i ⊆
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane)) ⁻¹'
      canonicalPhysicalRegion affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership := by
  intro t ht
  exact affineSliceImage_subset_canonicalPhysicalRegion A i ⟨t, ht, rfl⟩

/-- A one-piece canonical-envelope refinement leaves every anchored tangent
cell unchanged.  Its role is to close the set-theoretic incidence interface;
it is not the project's disjoint canonical allocation. -/
theorem affineJointCell_canonicalPhysicalRegion_eq_tangentCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) :
    affineJointCell A (fun k : ℕ => if k = 0 then
      canonicalPhysicalRegion affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership else ∅) i 0 =
      A.allocation.anchored.tangentCell i := by
  rw [show affineJointCell A (fun k : ℕ => if k = 0 then
      canonicalPhysicalRegion affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership else ∅) i 0 =
      A.allocation.anchored.tangentCell i ∩
        (actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane)) ⁻¹'
        canonicalPhysicalRegion affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership by
    simp [affineJointCell]]
  exact inter_eq_left.mpr
    (affineTangentCell_subset_preimage_canonicalPhysicalRegion A i)

end
end VPSP.G1_2AffineAnchoredCanonicalIncidence20260924

#print axioms VPSP.G1_2AffineAnchoredCanonicalIncidence20260924.affineSliceImage_subset_canonicalPhysicalRegion
#print axioms VPSP.G1_2AffineAnchoredCanonicalIncidence20260924.affineTangentCell_subset_preimage_canonicalPhysicalRegion
#print axioms VPSP.G1_2AffineAnchoredCanonicalIncidence20260924.affineJointCell_canonicalPhysicalRegion_eq_tangentCell

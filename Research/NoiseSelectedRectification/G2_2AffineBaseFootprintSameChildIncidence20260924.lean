import Research.NoiseSelectedRectification.G2_2AffineBaseFootprintAreaChargeMiddleware20260924

/-!
# Affine base-footprint same-child incidence middleware

The selected affine base-footprint route needs its derivative-kernel set to
lie in one literal cross-cell `(i,k)`.  This file factors that assertion into
the two exact obligations hidden by the intersection definition:

1. the footprint lies in anchored tangent cell `i`; and
2. its image under the actual zero-slice at that same anchored centre lies in
   canonical child `k`.

No child is selected here and no area, measure-preserving, density, or charge
claim is made.  The equivalence merely exposes the smallest same-object
geometric producers needed by the measured-map and area middleware.
-/

namespace VPSP.G2_2AffineBaseFootprintSameChildIncidence20260924

open Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Incidence of the exact base footprint with the exact affine cross-cell is
equivalent to anchored-cell incidence plus image incidence in the retained
canonical child.  The centre, map, allocation, and indices are identical on
both sides. -/
theorem canonicalOwnedBaseFootprint_subset_affineJointCell_iff
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (cell : Set Plane) (i k : ℕ) :
    canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
      affineJointCell A (affineCanonicalChild hnonescape hne) i k ↔
    canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
        A.allocation.anchored.tangentCell i ∧
      actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane) ''
        canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane) cell ⊆
        affineCanonicalChild hnonescape hne k := by
  constructor
  · intro hinc
    constructor
    · intro t ht
      exact (hinc ht).1
    · rintro z ⟨t, ht, rfl⟩
      exact (hinc ht).2
  · rintro ⟨htangent, hchild⟩ t ht
    exact ⟨htangent ht, hchild ⟨t, ht, rfl⟩⟩

/-- Forward constructor form of the exact same-child incidence interface. -/
theorem canonicalOwnedBaseFootprint_subset_affineJointCell_of_tangent_of_image
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (cell : Set Plane) (i k : ℕ)
    (htangent : canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) cell ⊆
        A.allocation.anchored.tangentCell i)
    (hchild : actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
      affineCanonicalChild hnonescape hne k) :
    canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
      affineJointCell A (affineCanonicalChild hnonescape hne) i k := by
  exact (canonicalOwnedBaseFootprint_subset_affineJointCell_iff
    A hnonescape hne cell i k).2 ⟨htangent, hchild⟩

end
end VPSP.G2_2AffineBaseFootprintSameChildIncidence20260924

#print axioms VPSP.G2_2AffineBaseFootprintSameChildIncidence20260924.canonicalOwnedBaseFootprint_subset_affineJointCell_iff
#print axioms VPSP.G2_2AffineBaseFootprintSameChildIncidence20260924.canonicalOwnedBaseFootprint_subset_affineJointCell_of_tangent_of_image

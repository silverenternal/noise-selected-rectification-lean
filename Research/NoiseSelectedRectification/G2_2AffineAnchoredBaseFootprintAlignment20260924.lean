import Research.NoiseSelectedRectification.G2_2AffineBaseFootprintSameChildIncidence20260924

/-!
# Affine anchored base-footprint alignment middleware

The anchored allocation already identifies the physical base of ambient cell
`i` with the actual-zero-slice image of tangent cell `i`.  That image equality
does not by itself identify an independently supplied selected base footprint
with a subset of the tangent cell: one additionally needs the selected
footprint's image to lie in the same physical base and injectivity of the same
actual-slice map on the two source sets.

This file records exactly those missing data and proves the source containment
needed by the same-child incidence atom.  No canonical child, measure, area,
density, or charge assertion is added.
-/

namespace VPSP.G2_2AffineAnchoredBaseFootprintAlignment20260924

open Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2ActualTangentSliceArea
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The smallest retained alignment data which lets one pull the anchored
physical-base image identity back to the independently defined selected base
footprint.  Both fields use the literal actual-zero-slice map at centre `i`.
-/
structure AffineAnchoredBaseFootprintAlignment
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (cell : Set Plane) (i : ℕ) : Prop where
  injOn_actualZeroSlice : Set.InjOn
    (actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane))
    (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ∪
      A.allocation.anchored.tangentCell i)
  footprint_image_subset_physicalBase :
    actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
      canonicalOwnedPhysicalBase affineSheetNSRSSkeleton
        (A.allocation.anchored.ambientCell i)

/-- Under injectivity of the literal actual slice on the two source sets, the
desired source containment is equivalent to containment of the selected
footprint image in the allocation's literal physical base.  The reverse
direction uses the pre-existing exact physical-base image identity. -/
theorem canonicalOwnedBaseFootprint_subset_anchoredTangentCell_iff_image_subset
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (cell : Set Plane) (i : ℕ)
    (hinj : Set.InjOn
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane))
      (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane) cell ∪
        A.allocation.anchored.tangentCell i)) :
    canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
        A.allocation.anchored.tangentCell i ↔
      actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane) ''
        canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane) cell ⊆
        canonicalOwnedPhysicalBase affineSheetNSRSSkeleton
          (A.allocation.anchored.ambientCell i) := by
  rw [canonicalOwnedPhysicalBase_eq_slice_image affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility A.allocation.anchored i]
  constructor
  · exact fun hsub => image_mono hsub
  · intro himage t ht
    rcases himage ⟨t, ht, rfl⟩ with ⟨s, hs, hst⟩
    have hts : t = s := hinj (Or.inl ht) (Or.inr hs) hst.symm
    simpa [hts] using hs

/-- The alignment structure discharges producer (1) of the exact same-child
incidence factorization. -/
theorem AffineAnchoredBaseFootprintAlignment.footprint_subset_tangentCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {cell : Set Plane} {i : ℕ}
    (h : AffineAnchoredBaseFootprintAlignment A cell i) :
    canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
      A.allocation.anchored.tangentCell i := by
  exact (canonicalOwnedBaseFootprint_subset_anchoredTangentCell_iff_image_subset
    A cell i h.injOn_actualZeroSlice).2 h.footprint_image_subset_physicalBase

end
end VPSP.G2_2AffineAnchoredBaseFootprintAlignment20260924

#print axioms VPSP.G2_2AffineAnchoredBaseFootprintAlignment20260924.canonicalOwnedBaseFootprint_subset_anchoredTangentCell_iff_image_subset
#print axioms VPSP.G2_2AffineAnchoredBaseFootprintAlignment20260924.AffineAnchoredBaseFootprintAlignment.footprint_subset_tangentCell

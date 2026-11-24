import Research.NoiseSelectedRectification.G1_2AffineSheetAnchoredAllocation20260923
import Research.NoiseSelectedRectification.G1_2ZeroFibreAnchoredSliceReassembly20260923

/-!
# Concrete affine reassembly of anchored actual zero slices

For the affine sheet, the strengthened zero-fibre allocation has a literal
countable reassembly by its actual tangent-slice images.  This remains a
zero-fibre result and does not identify these cells with any canonical
near-level allocation.
-/
namespace VPSP.G1_2AffineSheetAnchoredSliceReassembly20260923

open MeasureTheory Set
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSPhysicalBaseIncidence

noncomputable section

/-- The literal affine zero fibre is exactly the union of pairwise-disjoint
anchored physical bases.  Each such base is separately certified as an
actual-zero-slice image by the anchored allocation interface. -/
theorem exists_affineSheet_physicalBase_reassembly :
    ∃ A : ZeroFibreAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility,
      (⋃ i, canonicalOwnedPhysicalBase affineSheetNSRSSkeleton (A.ambientCell i)) =
        affineSheetNSRSSkeleton.zeroFibre := by
  obtain ⟨A, n, harea⟩ := exists_affineSheet_zeroFibreAnchoredSliceAllocation
  exact ⟨A, iUnion_canonicalOwnedPhysicalBase_eq_zeroFibre
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility A⟩

end
end VPSP.G1_2AffineSheetAnchoredSliceReassembly20260923

#print axioms VPSP.G1_2AffineSheetAnchoredSliceReassembly20260923.exists_affineSheet_physicalBase_reassembly

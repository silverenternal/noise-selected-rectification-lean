import Research.NoiseSelectedRectification.G1_2ZeroFibreAnchoredSliceReassembly20260923
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

/-!
# Explicit bridge from anchored zero slices to canonical allocated slices

A zero-fibre anchored allocation and a canonical near-level allocation are
independent objects.  This file records their necessary matching datum without
assuming a charge inequality: every anchored child is assigned a literal
canonical child index and its realized actual-zero-slice image is contained in
that child’s allocated stratum slice.
-/
namespace VPSP.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923

open MeasureTheory Set
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2ActualTangentSliceArea

noncomputable section

/-- The additional datum needed to use an anchored actual slice inside one
literal canonical allocated slice.  It does not mention `sliceCharge`, a
prior, a density, or a normal tube. -/
structure AnchoredCanonicalSliceBridge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (A : ZeroFibreAnchoredSliceAllocation data hclean) where
  canonicalIndex : ℕ → ℕ
  slice_image_subset : ∀ i,
    actualZeroSlice data hclean (A.center i : NSRSAmbient d) '' A.tangentCell i ⊆
      nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne
        (canonicalIndex i)

/-- The bridge’s named field is precisely the containment required by the
area-to-charge theorem for each anchored actual slice. -/
theorem actualZeroSlice_image_subset_canonicalSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (A : ZeroFibreAnchoredSliceAllocation data hclean)
    (B : AnchoredCanonicalSliceBridge data hclean howner hnonescape hne A)
    (i : ℕ) :
    actualZeroSlice data hclean (A.center i : NSRSAmbient d) '' A.tangentCell i ⊆
      nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne
        (B.canonicalIndex i) :=
  B.slice_image_subset i

/-- Equivalently, the anchored physical base itself lies in its explicitly
assigned canonical slice. -/
theorem physicalBase_subset_canonicalSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (A : ZeroFibreAnchoredSliceAllocation data hclean)
    (B : AnchoredCanonicalSliceBridge data hclean howner hnonescape hne A)
    (i : ℕ) :
    canonicalOwnedPhysicalBase data (A.ambientCell i) ⊆
      nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne
        (B.canonicalIndex i) := by
  rw [canonicalOwnedPhysicalBase_eq_slice_image data hclean A i]
  exact B.slice_image_subset i

end
end VPSP.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923

#print axioms VPSP.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923.actualZeroSlice_image_subset_canonicalSlice
#print axioms VPSP.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923.physicalBase_subset_canonicalSlice

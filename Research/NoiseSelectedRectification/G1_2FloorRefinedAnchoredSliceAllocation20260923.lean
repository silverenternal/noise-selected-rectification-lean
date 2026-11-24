import Research.NoiseSelectedRectification.G1_2ZeroFibreAnchoredSliceReassembly20260923

/-!
# Floor-refined anchored zero-slice allocations

This interface records the missing data needed to use local density floors
with a zero-fibre anchored allocation.  It carries no canonical allocation,
charge, prior, or normal-tube assertion.
-/
namespace VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923

open MeasureTheory Set
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2ActualTangentSliceArea

noncomputable section

/-- An anchored allocation together with one declared floor domain per child,
containing that child's realized actual zero slice. -/
structure FloorRefinedAnchoredSliceAllocation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) where
  anchored : ZeroFibreAnchoredSliceAllocation data hclean
  floorDomain : ℕ → Set (NSRSAmbient d)
  slice_image_subset_floor : ∀ i,
    actualZeroSlice data hclean (anchored.center i : NSRSAmbient d) ''
      anchored.tangentCell i ⊆ floorDomain i

/-- Every realized anchored actual slice lies in its declared floor domain. -/
theorem actualZeroSlice_image_subset_floorDomain
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : FloorRefinedAnchoredSliceAllocation data hclean) (i : ℕ) :
    actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
      A.anchored.tangentCell i ⊆ A.floorDomain i :=
  A.slice_image_subset_floor i

/-- Adding floor containment does not alter the exact zero-fibre reassembly
already certified by the anchored allocation. -/
theorem iUnion_actualZeroSlice_image_eq_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : FloorRefinedAnchoredSliceAllocation data hclean) :
    ⋃ i, actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
      A.anchored.tangentCell i = data.zeroFibre :=
  VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923.iUnion_actualZeroSlice_image_eq_zeroFibre
    data hclean A.anchored

/-- The physical bases of a floor-refined allocation remain pairwise
disjoint; this is inherited from its anchored component. -/
theorem pairwiseDisjoint_physicalBase
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : FloorRefinedAnchoredSliceAllocation data hclean) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ)
      (fun i => canonicalOwnedPhysicalBase data (A.anchored.ambientCell i)) :=
  pairwiseDisjoint_canonicalOwnedPhysicalBase data hclean A.anchored

end
end VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923

#print axioms VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923.actualZeroSlice_image_subset_floorDomain
#print axioms VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923.iUnion_actualZeroSlice_image_eq_zeroFibre
#print axioms VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923.pairwiseDisjoint_physicalBase

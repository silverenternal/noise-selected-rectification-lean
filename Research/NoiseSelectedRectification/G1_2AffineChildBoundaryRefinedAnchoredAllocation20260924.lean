import Research.NoiseSelectedRectification.G1_2AffineCrossIndexedOneTimeImageReassembly20260924

/-!
# Child-boundary-refined affine anchored allocation

The old affine anchored cells can meet several literal canonical children, so
they need not admit a single-child selector.  This file changes the allocation
rather than assuming such a selector: the new natural-number index decodes to
an old anchored index `i` and a canonical-child index `k`, and its tangent cell
is the exact inverse-image cross-cell `(i,k)`.

The resulting object is an actual
`ContinuousFloorRefinedAnchoredSliceAllocation` for the affine sheet.  Its
slice image is the pre-existing literal cross-image, is wholly contained in
canonical child `k`, the images are globally pairwise disjoint, and they
reassemble the literal zero fibre exactly once.  Thus the old selector
obstruction is removed at the allocation boundary; no selector for the
unrefined allocation is asserted.
-/

namespace VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924

open Set MeasureTheory Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

set_option maxHeartbeats 800000

abbrev Plane := NSRSAmbient 2

/-- The old anchored and literal canonical indices encoded by a new natural
index. -/
abbrev affineChildBoundaryIndex (n : ℕ) : ℕ × ℕ := Nat.unpair n

/-- The actual image of the refined cell.  This is the already verified
cross-image, not a newly chosen or propositionally substituted set. -/
abbrev affineChildBoundaryImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set Plane :=
  affineJointImage A hnonescape hne (affineChildBoundaryIndex n)

/-- Every encoded refined image is Borel in the common physical ambient
space. -/
theorem measurableSet_affineChildBoundaryImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (affineChildBoundaryImage A hnonescape hne n) :=
  measurableSet_affineJointImage A hnonescape hne
    (affineChildBoundaryIndex n).1 (affineChildBoundaryIndex n).2

/-- Each refined cross-image lies in the literal canonical child recorded by
the second decoded index. -/
theorem affineChildBoundaryImage_subset_canonicalChild
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affineChildBoundaryImage A hnonescape hne n ⊆
      affineCanonicalChild hnonescape hne (affineChildBoundaryIndex n).2 := by
  intro z hz
  rcases hz with ⟨t, ht, rfl⟩
  exact ht.2

/-- Every refined cross-image remains inside the literal zero fibre. -/
theorem affineChildBoundaryImage_subset_zeroFibre
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affineChildBoundaryImage A hnonescape hne n ⊆
      affineSheetNSRSSkeleton.zeroFibre := by
  intro z hz
  rcases hz with ⟨t, ht, rfl⟩
  have himage :
      actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center (affineChildBoundaryIndex n).1 : Plane) t ∈
      actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center (affineChildBoundaryIndex n).1 : Plane) ''
        A.allocation.anchored.tangentCell (affineChildBoundaryIndex n).1 :=
    ⟨t, ht.1, rfl⟩
  rw [A.allocation.anchored.slice_image_eq (affineChildBoundaryIndex n).1] at himage
  exact himage.2

/-- The literal cross-images remain globally pairwise disjoint after encoding
the product index by one natural number. -/
theorem pairwiseDisjoint_affineChildBoundaryImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (affineChildBoundaryImage A hnonescape hne)) := by
  intro n m hnm
  apply pairwiseDisjoint_affineJointImage A hnonescape hne
  intro hp
  apply hnm
  calc
    n = Nat.pair (affineChildBoundaryIndex n).1
        (affineChildBoundaryIndex n).2 := (Nat.pair_unpair n).symm
    _ = Nat.pair (affineChildBoundaryIndex m).1
        (affineChildBoundaryIndex m).2 := by rw [hp]
    _ = m := Nat.pair_unpair m

/-- The encoded refined images still reassemble the literal zero fibre. -/
theorem iUnion_affineChildBoundaryImage_eq_zeroFibre
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ n, affineChildBoundaryImage A hnonescape hne n) =
      affineSheetNSRSSkeleton.zeroFibre := by
  rw [← iUnion_affineJointImage_eq_zeroFibre A hnonescape hne]
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨affineChildBoundaryIndex n, hn⟩
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨p, hp⟩
    refine Set.mem_iUnion.mpr ⟨Nat.pair p.1 p.2, ?_⟩
    change z ∈ affineJointImage A hnonescape hne
      (Nat.unpair (Nat.pair p.1 p.2))
    rw [Nat.unpair_pair]
    exact hp

/-- Any fixed physical ambient measure is reassembled exactly once by the
encoded child-boundary-refined image family. -/
theorem measure_zeroFibre_eq_tsum_affineChildBoundaryImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (μ : Measure Plane) :
    μ affineSheetNSRSSkeleton.zeroFibre =
      ∑' n, μ (affineChildBoundaryImage A hnonescape hne n) := by
  rw [← iUnion_affineChildBoundaryImage_eq_zeroFibre A hnonescape hne]
  exact measure_iUnion
    (pairwiseDisjoint_affineChildBoundaryImage A hnonescape hne)
    (measurableSet_affineChildBoundaryImage A hnonescape hne)

/-- The child-boundary refinement as a genuine affine anchored allocation.
The ambient cell is its exact cross-image, and the tangent cell is its exact
cross-preimage. -/
def affineChildBoundaryRefinedAnchored
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ZeroFibreAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility where
  center n := A.allocation.anchored.center (affineChildBoundaryIndex n).1
  ambientCell n := affineChildBoundaryImage A hnonescape hne n
  tangentCell n := affineJointCell A (affineCanonicalChild hnonescape hne)
    (affineChildBoundaryIndex n).1 (affineChildBoundaryIndex n).2
  ambient_measurable n :=
    measurableSet_affineChildBoundaryImage A hnonescape hne n
  ambient_pairwise_disjoint :=
    pairwiseDisjoint_affineChildBoundaryImage A hnonescape hne
  zeroFibre_covered := by
    rw [← iUnion_affineChildBoundaryImage_eq_zeroFibre A hnonescape hne]
  tangent_measurable n := measurableSet_affineJointCell A
    (affineCanonicalChild hnonescape hne)
    (fun k => measurableSet_nearLevelCanonicalAllocatedStratumSlice
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k)
    (affineChildBoundaryIndex n).1 (affineChildBoundaryIndex n).2
  slice_image_eq n := by
    change affineChildBoundaryImage A hnonescape hne n =
      affineChildBoundaryImage A hnonescape hne n ∩
        affineSheetNSRSSkeleton.zeroFibre
    exact (inter_eq_left.mpr
      (affineChildBoundaryImage_subset_zeroFibre A hnonescape hne n)).symm

/-- Retain the old floor domain and intersect it with the exact canonical
child.  The refined actual image lies in both factors. -/
def affineChildBoundaryRefinedFloor
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    FloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility where
  anchored := affineChildBoundaryRefinedAnchored A hnonescape hne
  floorDomain n := A.allocation.floorDomain (affineChildBoundaryIndex n).1 ∩
    affineCanonicalChild hnonescape hne (affineChildBoundaryIndex n).2
  slice_image_subset_floor n := by
    intro z hz
    have hzchild :=
      affineChildBoundaryImage_subset_canonicalChild A hnonescape hne n hz
    constructor
    · apply A.allocation.slice_image_subset_floor (affineChildBoundaryIndex n).1
      rcases hz with ⟨t, ht, rfl⟩
      exact ⟨t, ht.1, rfl⟩
    · exact hzchild

/-- The original slice continuity restricts to every exact cross-preimage, so
the refined family is again a continuous floor-refined allocation. -/
def affineChildBoundaryRefinedAllocation
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility where
  allocation := affineChildBoundaryRefinedFloor A hnonescape hne
  continuousOn_actualZeroSlice n :=
    (A.continuousOn_actualZeroSlice (affineChildBoundaryIndex n).1).mono
      inter_subset_left

/-- The new allocation has the desired literal one-child containment with
the canonical index given by the second decoded component. -/
theorem refined_slice_image_subset_literal_canonicalChild
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      ((affineChildBoundaryRefinedAllocation A hnonescape hne).allocation.anchored.center n :
        Plane) ''
      (affineChildBoundaryRefinedAllocation A hnonescape hne).allocation.anchored.tangentCell n ⊆
      affineCanonicalChild hnonescape hne (affineChildBoundaryIndex n).2 := by
  exact affineChildBoundaryImage_subset_canonicalChild A hnonescape hne n

/-- Consequently the refined allocation, unlike the old unrefined one,
constructs the exact existing single-child-selector interface. -/
theorem refined_hasAffineSingleCanonicalChildSelector
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    HasAffineSingleCanonicalChildSelector
      (affineChildBoundaryRefinedAllocation A hnonescape hne) hnonescape hne := by
  exact ⟨fun n => (affineChildBoundaryIndex n).2,
    refined_slice_image_subset_literal_canonicalChild A hnonescape hne⟩

/-- The exact old bridge interface is therefore available for the refined
allocation without an extra geometric premise. -/
theorem exists_refined_anchoredCanonicalSliceBridge
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ _ : AnchoredCanonicalSliceBridge affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
      (affineChildBoundaryRefinedAllocation A hnonescape hne).allocation.anchored,
      True := by
  exact (hasAffineSingleCanonicalChildSelector_iff_exists_bridge
    (affineChildBoundaryRefinedAllocation A hnonescape hne) hnonescape hne).mp
      (refined_hasAffineSingleCanonicalChildSelector A hnonescape hne)

end
end VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924

#print axioms VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924.affineChildBoundaryImage_subset_canonicalChild
#print axioms VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924.iUnion_affineChildBoundaryImage_eq_zeroFibre
#print axioms VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924.measure_zeroFibre_eq_tsum_affineChildBoundaryImage
#print axioms VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924.refined_slice_image_subset_literal_canonicalChild
#print axioms VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924.refined_hasAffineSingleCanonicalChildSelector
#print axioms VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924.exists_refined_anchoredCanonicalSliceBridge

import Research.NoiseSelectedRectification.G1_2AffineContinuousJointRefinementInterface20260924
import Research.NoiseSelectedRectification.G1_2ActualSliceJointRefinementImage20260924
import Research.NoiseSelectedRectification.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

/-!
# Affine anchored/canonical child-level joint bridge

The existing affine anchored allocation and the existing canonical near-level
allocation have different cells.  Their literal zero slices nonetheless admit
a genuine *cross-indexed* refinement: for every anchored index `i` and
canonical index `k`, the tangent cross-cell maps precisely to the intersection
of the old anchored slice image and canonical child `k`.  The canonical
children partition the zero fibre, hence these cross-images reassemble each
anchored slice image exactly.

This does not select one canonical child for an entire anchored cell.  Such a
selection is equivalent to an additional single-child containment datum; the
last two theorems state that necessary-and-sufficient interface explicitly.
No `sliceCharge`, frozen-Haar, nonescape conclusion, or posterior conclusion
is supplied here.
-/

namespace VPSP.G1_2AffineJointCanonicalChildBridge20260924

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2ActualSliceJointRefinementImage20260924
open VPSP.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

set_option maxHeartbeats 800000

abbrev Plane := NSRSAmbient 2

/-- The actual pre-existing labelled canonical slice family. -/
abbrev affineCanonicalChild
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) : Set Plane :=
  nearLevelCanonicalAllocatedStratumSlice affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k

/-- The existing labelled canonical allocation covers the literal zero fibre.
This wrapper prevents dependent tangent-chart terms from rewriting the
zero-fibre predicate itself. -/
theorem zeroFibre_subset_iUnion_affineCanonicalChild
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    affineSheetNSRSSkeleton.zeroFibre ⊆ ⋃ k, affineCanonicalChild hnonescape hne k := by
  rw [zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne]

/-- Every returned anchored tangent cell is covered by the preimages of the
actual canonical children.  The proof uses the exact anchored slice-image
equality and the existing canonical zero-fibre partition. -/
theorem affineTangentCell_subset_preimage_canonicalChildren
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i : ℕ) :
    A.allocation.anchored.tangentCell i ⊆
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane)) ⁻¹'
        (⋃ k, affineCanonicalChild hnonescape hne k) := by
  intro t ht
  have himage : actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) t ∈
      actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
        A.allocation.anchored.tangentCell i := ⟨t, ht, rfl⟩
  rw [A.allocation.anchored.slice_image_eq i] at himage
  exact zeroFibre_subset_iUnion_affineCanonicalChild hnonescape hne himage.2

/-- The canonical cross-cells reassemble each individual anchored tangent
cell, retaining canonical index `k` rather than collapsing it to a choice. -/
theorem iUnion_affineJointCell_canonicalChildren_eq_tangentCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i : ℕ) :
    (⋃ k, affineJointCell A (affineCanonicalChild hnonescape hne) i k) =
      A.allocation.anchored.tangentCell i := by
  exact iUnion_affineJointCell_eq_tangentCell A (affineCanonicalChild hnonescape hne) i
    (affineTangentCell_subset_preimage_canonicalChildren A hnonescape hne i)

/-- Each cross-indexed actual slice image is exactly the old anchored image
intersected with its one literal canonical child. -/
theorem affineJointCell_image_eq_anchoredImage_inter_canonicalChild
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i k : ℕ) :
    actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) ''
      affineJointCell A (affineCanonicalChild hnonescape hne) i k =
    (actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) ''
      A.allocation.anchored.tangentCell i) ∩ affineCanonicalChild hnonescape hne k := by
  ext z
  constructor
  · rintro ⟨t, ⟨ht, htchild⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, htchild⟩
  · rintro ⟨⟨t, ht, rfl⟩, htchild⟩
    exact ⟨t, ⟨ht, htchild⟩, rfl⟩

/-- For each fixed anchored chart, the tangent cross-cells are pairwise
disjoint because the literal canonical children are pairwise disjoint. -/
theorem pairwiseDisjoint_affineJointCell_canonicalChildren
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i : ℕ) :
    Pairwise (Function.onFun Disjoint
      (fun k => affineJointCell A (affineCanonicalChild hnonescape hne) i k)) := by
  intro k l hkl
  exact (Disjoint.preimage
    (actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane))
    (pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hkl)).mono
    inter_subset_right inter_subset_right

/-- The actual slice images of distinct cross-cells are also disjoint: each
is contained in its retained canonical child. -/
theorem pairwiseDisjoint_affineJointCell_images_canonicalChildren
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i : ℕ) :
    Pairwise (Function.onFun Disjoint (fun k =>
      actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
        affineJointCell A (affineCanonicalChild hnonescape hne) i k)) := by
  intro k l hkl
  change Disjoint
    (actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) ''
      affineJointCell A (affineCanonicalChild hnonescape hne) i k)
    (actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) ''
      affineJointCell A (affineCanonicalChild hnonescape hne) i l)
  rw [affineJointCell_image_eq_anchoredImage_inter_canonicalChild A hnonescape hne i k,
    affineJointCell_image_eq_anchoredImage_inter_canonicalChild A hnonescape hne i l]
  exact (pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hkl).mono
      inter_subset_right inter_subset_right

/-- The image pieces cover exactly the old anchored actual slice image. -/
theorem iUnion_affineJointCell_image_canonicalChildren_eq_anchoredImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i : ℕ) :
    (⋃ k, actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) ''
      affineJointCell A (affineCanonicalChild hnonescape hne) i k) =
    actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) ''
      A.allocation.anchored.tangentCell i := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨k, t, ht, rfl⟩
    exact ⟨t, ht.1, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have htcover : t ∈ ⋃ k, affineJointCell A (affineCanonicalChild hnonescape hne) i k := by
      rw [iUnion_affineJointCell_canonicalChildren_eq_tangentCell A hnonescape hne i]
      exact ht
    rcases Set.mem_iUnion.mp htcover with ⟨k, htk⟩
    exact Set.mem_iUnion.mpr ⟨k, t, htk, rfl⟩

/-- A selector is precisely the extra datum needed to collapse the genuine
cross-indexed bridge back to one canonical child per anchored cell. -/
def HasAffineSingleCanonicalChildSelector
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) : Prop :=
  ∃ selector : ℕ → ℕ, ∀ i,
    actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) '' A.allocation.anchored.tangentCell i ⊆
      affineCanonicalChild hnonescape hne (selector i)

/-- A single-child selector constructs exactly the pre-existing bridge
interface, and no weaker union-coverage fact is used. -/
theorem hasAffineSingleCanonicalChildSelector_iff_exists_bridge
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    HasAffineSingleCanonicalChildSelector A hnonescape hne ↔
      ∃ _ : AnchoredCanonicalSliceBridge affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
        A.allocation.anchored, True := by
  constructor
  · rintro ⟨selector, hselector⟩
    refine ⟨{ canonicalIndex := selector, slice_image_subset := ?_ }, trivial⟩
    intro i
    exact hselector i
  · rintro ⟨B, -⟩
    exact ⟨B.canonicalIndex, B.slice_image_subset⟩

end
end VPSP.G1_2AffineJointCanonicalChildBridge20260924

#print axioms VPSP.G1_2AffineJointCanonicalChildBridge20260924.affineTangentCell_subset_preimage_canonicalChildren
#print axioms VPSP.G1_2AffineJointCanonicalChildBridge20260924.iUnion_affineJointCell_canonicalChildren_eq_tangentCell
#print axioms VPSP.G1_2AffineJointCanonicalChildBridge20260924.affineJointCell_image_eq_anchoredImage_inter_canonicalChild
#print axioms VPSP.G1_2AffineJointCanonicalChildBridge20260924.pairwiseDisjoint_affineJointCell_canonicalChildren
#print axioms VPSP.G1_2AffineJointCanonicalChildBridge20260924.pairwiseDisjoint_affineJointCell_images_canonicalChildren
#print axioms VPSP.G1_2AffineJointCanonicalChildBridge20260924.iUnion_affineJointCell_image_canonicalChildren_eq_anchoredImage
#print axioms VPSP.G1_2AffineJointCanonicalChildBridge20260924.hasAffineSingleCanonicalChildSelector_iff_exists_bridge

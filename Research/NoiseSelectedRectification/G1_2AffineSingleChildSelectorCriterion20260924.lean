import Research.NoiseSelectedRectification.G1_2AffineJointCanonicalChildBridge20260924

/-!
# Exact one-child criterion for affine anchored/canonical refinement

The affine anchored allocation and the canonical allocation are already joined
by a cross-indexed family.  This middleware identifies the exact stronger
property needed to collapse that family to one child per anchored cell:
selected cross-cell equality with the original tangent cell.  It creates no
selector from coverage alone.
-/

namespace VPSP.G1_2AffineSingleChildSelectorCriterion20260924

open Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

set_option maxHeartbeats 800000

abbrev Plane := NSRSAmbient 2

/-- The existing one-child selector is equivalent to a selector whose chosen
cross-cell is exactly the original tangent cell.  This criterion composes
only the actual affine tangent cell and its same-chart canonical preimage. -/
theorem hasAffineSingleCanonicalChildSelector_iff_exists_jointCell_eq
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    HasAffineSingleCanonicalChildSelector A hnonescape hne ↔
      ∃ selector : ℕ → ℕ, ∀ i,
        affineJointCell A (affineCanonicalChild hnonescape hne) i (selector i) =
          A.allocation.anchored.tangentCell i := by
  constructor
  · rintro ⟨selector, hselector⟩
    refine ⟨selector, fun i => ?_⟩
    apply Subset.antisymm
    · exact inter_subset_left
    · intro t ht
      refine ⟨ht, ?_⟩
      exact hselector i ⟨t, ht, rfl⟩
  · rintro ⟨selector, hjoint⟩
    refine ⟨selector, fun i z hz => ?_⟩
    rcases hz with ⟨t, ht, rfl⟩
    have htjoint : t ∈ affineJointCell A (affineCanonicalChild hnonescape hne) i
        (selector i) := by
      rw [hjoint i]
      exact ht
    exact htjoint.2

/-- A concrete sufficient interface for the old bridge is exact retention of
one joint child for every anchored tangent cell.  The result exposes the
prior bridge without inferring its premise from union coverage. -/
theorem exists_affineAnchoredCanonicalSliceBridge_of_jointCell_eq
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (selector : ℕ → ℕ)
    (hjoint : ∀ i, affineJointCell A (affineCanonicalChild hnonescape hne) i
      (selector i) = A.allocation.anchored.tangentCell i) :
    ∃ B : AnchoredCanonicalSliceBridge affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
      A.allocation.anchored, B.canonicalIndex = selector := by
  refine ⟨{ canonicalIndex := selector, slice_image_subset := ?_ }, rfl⟩
  intro i z hz
  rcases hz with ⟨t, ht, rfl⟩
  have htjoint : t ∈ affineJointCell A (affineCanonicalChild hnonescape hne) i
      (selector i) := by
    rw [hjoint i]
    exact ht
  exact htjoint.2

end
end VPSP.G1_2AffineSingleChildSelectorCriterion20260924

#print axioms VPSP.G1_2AffineSingleChildSelectorCriterion20260924.hasAffineSingleCanonicalChildSelector_iff_exists_jointCell_eq
#print axioms VPSP.G1_2AffineSingleChildSelectorCriterion20260924.exists_affineAnchoredCanonicalSliceBridge_of_jointCell_eq

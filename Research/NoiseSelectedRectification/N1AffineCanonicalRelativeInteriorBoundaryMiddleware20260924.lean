import Research.NoiseSelectedRectification.N1AffinePairSpecificRelativeInteriorCentres20260924
import Research.NoiseSelectedRectification.G2_2DisjointificationInteriorObstruction20260923

/-!
# Relative-interior cores and the canonical-child boundary remainder

The literal affine canonical children are obtained by least-index
disjointification of a countable family of open sources.  The subtraction can
destroy relative interior.  This file isolates the largest elementary open
core available from the construction and the exact remainder which must be
handled by a boundary theorem.

No nullity of that remainder is asserted.  The sources in the current API are
only known to be open, and an open subset of a line may have a boundary of
positive one-dimensional measure.
-/

namespace VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924

open Filter Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The finite union removed before allocation source `k` is installed. -/
def affineCanonicalPreviousSources
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) : Set Plane :=
  ⋃ j ∈ (Finset.range k : Set ℕ),
    nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j

/-- A relatively open part of child `k`: stay in its source and away from the
closure of every earlier source. -/
def affineCanonicalRelativeInteriorCore
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) : Set Plane :=
  (nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k \
    closure (affineCanonicalPreviousSources hnonescape hne k)) ∩
      affineSheetNSRSSkeleton.zeroFibre

/-- The exact part of child `k` which the elementary relative-open core does
not capture.  These are points outside all earlier sources but in their
closure. -/
def affineCanonicalBoundaryRemainder
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) : Set Plane :=
  ((nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k ∩
    closure (affineCanonicalPreviousSources hnonescape hne k)) \
      affineCanonicalPreviousSources hnonescape hne k) ∩
        affineSheetNSRSSkeleton.zeroFibre

/-- The open-source disjointification gives an exact core/boundary split of
each literal affine canonical child. -/
theorem affineCanonicalChild_eq_relativeInteriorCore_union_boundaryRemainder
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) :
    affineCanonicalChild hnonescape hne k =
      affineCanonicalRelativeInteriorCore hnonescape hne k ∪
        affineCanonicalBoundaryRemainder hnonescape hne k := by
  change nearLevelCanonicalAllocatedStratumSlice affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k = _
  rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k]
  change
    (nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k \
      affineCanonicalPreviousSources hnonescape hne k) ∩
        affineSheetNSRSSkeleton.zeroFibre = _
  ext x
  simp only [affineCanonicalRelativeInteriorCore,
    affineCanonicalBoundaryRemainder, mem_inter_iff, Set.mem_sdiff, mem_union]
  constructor
  · rintro ⟨⟨hxsource, hxprevious⟩, hxzero⟩
    by_cases hxclosure : x ∈ closure (affineCanonicalPreviousSources hnonescape hne k)
    · exact Or.inr ⟨⟨⟨hxsource, hxclosure⟩, hxprevious⟩, hxzero⟩
    · exact Or.inl ⟨⟨hxsource, hxclosure⟩, hxzero⟩
  · rintro (hxcore | hxboundary)
    · exact ⟨⟨hxcore.1.1, fun hx => hxcore.1.2 (subset_closure hx)⟩, hxcore.2⟩
    · exact ⟨⟨hxboundary.1.1.1, hxboundary.1.2⟩, hxboundary.2⟩

/-- Every point of the displayed core is a genuine relative-interior point
of its literal canonical child. -/
theorem affineCanonicalChild_mem_nhdsWithin_of_mem_relativeInteriorCore
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) {x : Plane}
    (hx : x ∈ affineCanonicalRelativeInteriorCore hnonescape hne k) :
    affineCanonicalChild hnonescape hne k ∈
      nhdsWithin x affineSheetNSRSSkeleton.zeroFibre := by
  let O : Set Plane :=
    nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k \
      closure (affineCanonicalPreviousSources hnonescape hne k)
  have hsourceOpen : IsOpen
      (nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k) := by
    exact isOpen_nearLevelCanonicalSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
      (nearLevelCanonicalAllocationCenters affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k)
  have hOopen : IsOpen O := by
    dsimp only [O]
    exact IsOpen.sdiff hsourceOpen isClosed_closure
  have hxO : x ∈ O := hx.1
  have hcoreNhds : affineCanonicalRelativeInteriorCore hnonescape hne k ∈
      nhdsWithin x affineSheetNSRSSkeleton.zeroFibre := by
    simpa only [affineCanonicalRelativeInteriorCore, O, inter_comm] using
      (inter_mem_nhdsWithin affineSheetNSRSSkeleton.zeroFibre
        (hOopen.mem_nhds hxO))
  filter_upwards [hcoreNhds] with y hy
  rw [affineCanonicalChild_eq_relativeInteriorCore_union_boundaryRemainder]
  exact Or.inl hy

/-- The old-row/new-child cross-image restricted to the safe core. -/
def affineAnchoredCanonicalCoreCrossImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) : Set Plane :=
  affineAnchoredSliceImage A p.1 ∩
    affineCanonicalRelativeInteriorCore hnonescape hne p.2

/-- Membership in the safe core cross-image constructs the strengthened
pair-specific centre required by the selected-square localization. -/
theorem nonempty_relativeInteriorCentre_of_mem_coreCrossImage
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {p : ℕ × ℕ} {x : Plane}
    (hx : x ∈ affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    Nonempty (AffinePairRelativeInteriorCentre A hnonescape hne p) := by
  refine ⟨{
    center := ⟨x, hx.2.2⟩
    center_mem_anchoredSliceImage := hx.1
    child_mem_nhdsWithin := ?_ }⟩
  exact affineCanonicalChild_mem_nhdsWithin_of_mem_relativeInteriorCore
    hnonescape hne p.2 hx.2

/-- The only possible loss from the core cross-image is the explicit child
boundary remainder. -/
theorem affineAnchoredCanonicalCrossImage_eq_core_union_boundary
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    affineAnchoredCanonicalCrossImage A hnonescape hne p =
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ∪
        (affineAnchoredSliceImage A p.1 ∩
          affineCanonicalBoundaryRemainder hnonescape hne p.2) := by
  unfold affineAnchoredCanonicalCrossImage affineAnchoredCanonicalCoreCrossImage
  rw [affineCanonicalChild_eq_relativeInteriorCore_union_boundaryRemainder]
  ext x
  simp only [mem_inter_iff, mem_union]
  tauto

/-- A measure-specific boundary-null producer is sufficient to turn the
relative-interior cores into an a.e. cover of the zero fibre.  This theorem
does not manufacture the nullity premise. -/
theorem ae_mem_iUnion_relativeInteriorCore_of_boundary_null
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (μ : Measure Plane)
    (hboundary : ∀ k, μ (affineCanonicalBoundaryRemainder hnonescape hne k) = 0) :
    ∀ᵐ x ∂μ, x ∈ affineSheetNSRSSkeleton.zeroFibre →
      x ∈ ⋃ k, affineCanonicalRelativeInteriorCore hnonescape hne k := by
  have hnull : μ (⋃ k, affineCanonicalBoundaryRemainder hnonescape hne k) = 0 :=
    measure_iUnion_null hboundary
  have hae : ∀ᵐ x ∂μ,
      x ∉ ⋃ k, affineCanonicalBoundaryRemainder hnonescape hne k := by
    apply ae_iff.mpr
    simpa only [not_not, setOf_mem_eq] using hnull
  filter_upwards [hae] with x hx xzero
  have hxchild := zeroFibre_subset_iUnion_affineCanonicalChild hnonescape hne xzero
  rcases Set.mem_iUnion.mp hxchild with ⟨k, hxk⟩
  rw [affineCanonicalChild_eq_relativeInteriorCore_union_boundaryRemainder] at hxk
  rcases hxk with hxcore | hxboundary
  · exact Set.mem_iUnion.mpr ⟨k, hxcore⟩
  · exact False.elim (hx (Set.mem_iUnion.mpr ⟨k, hxboundary⟩))

end
end VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924

#print axioms VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924.affineCanonicalChild_eq_relativeInteriorCore_union_boundaryRemainder
#print axioms VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924.affineCanonicalChild_mem_nhdsWithin_of_mem_relativeInteriorCore
#print axioms VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924.nonempty_relativeInteriorCentre_of_mem_coreCrossImage
#print axioms VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924.ae_mem_iUnion_relativeInteriorCore_of_boundary_null

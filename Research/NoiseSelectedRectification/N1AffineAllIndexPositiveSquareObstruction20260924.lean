import Research.NoiseSelectedRectification.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareRawFrozenCOV20260924

/-!
# Affine all-index positive-square obstruction

Child-boundary refinement repeats the old anchored centre for every canonical
child index.  Consequently the literal positive-radius selected squares at
all encoded indices cannot be pairwise disjoint: the indices `(i,0)` and
`(i,1)` are distinct but their squares contain the same centre.

The final definitions record the smallest safe clipping operation.  It is a
measurable disjoint source-trace family, not a positive-thickness normal tube.
-/

namespace VPSP.N1AffineAllIndexPositiveSquareObstruction20260924

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- A positive-radius literal affine coordinate square contains the physical
point used as its centre. -/
theorem mem_affineSquareAmbientPullback_center
    (x : Plane) {delta : ℝ} (hdelta : 0 < delta) :
    x ∈ affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate x) delta := by
  change affineSheetGlobalProductCoordinate x ∈
    affineCoordinateSquare (affineSheetGlobalProductCoordinate x) delta
  simp [affineCoordinateSquare, hdelta]

/-- The exact selected-square shape used by the local normal-tube theorem,
now attempted at every child-boundary-refined index. -/
def affineChildBoundaryPositiveSquare
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n : ℕ) : Set Plane :=
  affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate
      ((affineChildBoundaryRefinedAllocation A hnonescape hne).allocation.anchored.center n :
        Plane))
    (radius n)

/-- Literal obstruction to parameterising the `(0,0)` positive square over
all encoded `(i,k)`: two distinct child indices over one old anchored index
have the same centre, hence their positive squares intersect. -/
theorem not_pairwiseDisjoint_affineChildBoundaryPositiveSquare
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (hradius : ∀ n, 0 < radius n) (i : ℕ) :
    ¬ Pairwise (Function.onFun Disjoint
      (affineChildBoundaryPositiveSquare A hnonescape hne radius)) := by
  intro hpair
  have hindices : Nat.pair i 0 ≠ Nat.pair i 1 := by
    intro h
    have hu := congrArg Nat.unpair h
    simp at hu
  have hdisjoint := hpair hindices
  let x : Plane := A.allocation.anchored.center i
  have hcenter0 :
      ((affineChildBoundaryRefinedAllocation A hnonescape hne).allocation.anchored.center
        (Nat.pair i 0) : Plane) = x := by
    simp [affineChildBoundaryRefinedAllocation,
      affineChildBoundaryRefinedFloor, affineChildBoundaryRefinedAnchored,
      affineChildBoundaryIndex, x]
  have hcenter1 :
      ((affineChildBoundaryRefinedAllocation A hnonescape hne).allocation.anchored.center
        (Nat.pair i 1) : Plane) = x := by
    simp [affineChildBoundaryRefinedAllocation,
      affineChildBoundaryRefinedFloor, affineChildBoundaryRefinedAnchored,
      affineChildBoundaryIndex, x]
  have hx0 : x ∈ affineChildBoundaryPositiveSquare A hnonescape hne radius
      (Nat.pair i 0) := by
    rw [affineChildBoundaryPositiveSquare, hcenter0]
    exact mem_affineSquareAmbientPullback_center x (hradius (Nat.pair i 0))
  have hx1 : x ∈ affineChildBoundaryPositiveSquare A hnonescape hne radius
      (Nat.pair i 1) := by
    rw [affineChildBoundaryPositiveSquare, hcenter1]
    exact mem_affineSquareAmbientPullback_center x (hradius (Nat.pair i 1))
  exact Set.disjoint_left.mp hdisjoint hx0 hx1

/-- A viable ambient owner rule is to disjointify the overlapping candidate
squares.  This changes the physical cells, so every later local certificate
must be restricted to this exact subset. -/
def affineChildBoundaryDisjointifiedPositiveSquare
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) : ℕ → Set Plane :=
  disjointifyCover (affineChildBoundaryPositiveSquare A hnonescape hne radius)

theorem measurableSet_affineChildBoundaryDisjointifiedPositiveSquare
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n : ℕ) :
    MeasurableSet
      (affineChildBoundaryDisjointifiedPositiveSquare A hnonescape hne radius n) := by
  exact measurableSet_disjointifyCover _
    (fun m => measurableSet_affineSquareAmbientPullback _ _) n

theorem pairwiseDisjoint_affineChildBoundaryDisjointifiedPositiveSquare
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) :
    Pairwise (Function.onFun Disjoint
      (affineChildBoundaryDisjointifiedPositiveSquare A hnonescape hne radius)) :=
  pairwiseDisjoint_disjointifyCover _

theorem affineChildBoundaryDisjointifiedPositiveSquare_subset
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n : ℕ) :
    affineChildBoundaryDisjointifiedPositiveSquare A hnonescape hne radius n ⊆
      affineChildBoundaryPositiveSquare A hnonescape hne radius n := by
  intro x hx
  exact hx.1

/-- Minimal literal clipping of each attempted square by its already
disjoint same-index actual cross-image. -/
def affineChildBoundaryClippedSquare
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n : ℕ) : Set Plane :=
  affineChildBoundaryPositiveSquare A hnonescape hne radius n ∩
    affineChildBoundaryImage A hnonescape hne n

theorem measurableSet_affineChildBoundaryClippedSquare
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (affineChildBoundaryClippedSquare A hnonescape hne radius n) := by
  exact (measurableSet_affineSquareAmbientPullback _ _).inter
    (measurableSet_affineChildBoundaryImage A hnonescape hne n)

theorem pairwiseDisjoint_affineChildBoundaryClippedSquare
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) :
    Pairwise (Function.onFun Disjoint
      (affineChildBoundaryClippedSquare A hnonescape hne radius)) := by
  intro n m hnm
  exact (pairwiseDisjoint_affineChildBoundaryImage A hnonescape hne hnm).mono
    inter_subset_right inter_subset_right

theorem affineChildBoundaryClippedSquare_subset_square_and_sameImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n : ℕ) :
    affineChildBoundaryClippedSquare A hnonescape hne radius n ⊆
        affineChildBoundaryPositiveSquare A hnonescape hne radius n ∧
      affineChildBoundaryClippedSquare A hnonescape hne radius n ⊆
        affineChildBoundaryImage A hnonescape hne n :=
  ⟨inter_subset_left, inter_subset_right⟩

/-- Safe clipping stays on the literal zero fibre; this records why the
clipped family is source-trace middleware rather than a normal tube. -/
theorem affineChildBoundaryClippedSquare_subset_zeroFibre
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n : ℕ) :
    affineChildBoundaryClippedSquare A hnonescape hne radius n ⊆
      affineSheetNSRSSkeleton.zeroFibre :=
  inter_subset_right.trans
    (affineChildBoundaryImage_subset_zeroFibre A hnonescape hne n)

end
end VPSP.N1AffineAllIndexPositiveSquareObstruction20260924

#print axioms VPSP.N1AffineAllIndexPositiveSquareObstruction20260924.mem_affineSquareAmbientPullback_center
#print axioms VPSP.N1AffineAllIndexPositiveSquareObstruction20260924.not_pairwiseDisjoint_affineChildBoundaryPositiveSquare
#print axioms VPSP.N1AffineAllIndexPositiveSquareObstruction20260924.measurableSet_affineChildBoundaryDisjointifiedPositiveSquare
#print axioms VPSP.N1AffineAllIndexPositiveSquareObstruction20260924.pairwiseDisjoint_affineChildBoundaryDisjointifiedPositiveSquare
#print axioms VPSP.N1AffineAllIndexPositiveSquareObstruction20260924.measurableSet_affineChildBoundaryClippedSquare
#print axioms VPSP.N1AffineAllIndexPositiveSquareObstruction20260924.pairwiseDisjoint_affineChildBoundaryClippedSquare
#print axioms VPSP.N1AffineAllIndexPositiveSquareObstruction20260924.affineChildBoundaryClippedSquare_subset_zeroFibre

import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924
import Research.NoiseSelectedRectification.G1_2RefinedSourceWindowCountableAllocation20260921

/-!
# First-cell retention for selected-square physical-base alignment

The concrete anchored allocation is built from
`disjointifyCover U`.  General labels need not retain their own centres:
earlier members of the cover are subtracted.  Label zero is different: no
earlier set is subtracted, so its allocated ambient cell is exactly the open
parent neighbourhood `U 0` and contains `center 0`.

This file proves that fact at the actual refined-cover constructor and records
the minimal payload which the later anchored-allocation packaging must retain.
Together with a neighbourhood inverse window, the selected-square middleware
can therefore use label zero and shrink one square into the same ambient cell.
-/

namespace VPSP.G2_2AffineFirstCellPhysicalBaseRetention20260924

open Set Metric Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- At index zero, disjointification removes no preceding cover member. -/
theorem disjointifyCover_zero_eq {X : Type*} (U : ℕ → Set X) :
    disjointifyCover U 0 = U 0 := by
  simp [disjointifyCover]

/-- The actual refined-cover constructor admits a selected enumeration whose
first allocated cell is open and contains its own selected centre.  These two
facts are derived here from the concrete `disjointifyCover` definition; they
are not hypotheses added to an abstract allocation. -/
theorem exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre_firstCell_open_centered
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (hopen : ∀ x, IsOpen (commonWindow x))
    (hmem : ∀ x, (x : NSRSAmbient d) ∈ commonWindow x)
    (hne : data.zeroFibre.Nonempty) :
    ∃ centers : ℕ → data.zeroFibre,
      let U : ℕ → Set (NSRSAmbient d) := fun n =>
        refinedSourceWindowNeighborhood data hclean howner commonWindow (centers n)
      (∀ n, IsOpen (U n)) ∧
      (∀ n, MeasurableSet (disjointifyCover U n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
      data.zeroFibre ⊆ ⋃ n, disjointifyCover U n ∧
      (∀ n, disjointifyCover U n ⊆ U n) ∧
      IsOpen (disjointifyCover U 0) ∧
      (centers 0 : NSRSAmbient d) ∈ disjointifyCover U 0 := by
  obtain ⟨centers, hopenU, hmeas, hdisjoint, hcover, hsub⟩ :=
    exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
      data hclean howner commonWindow hopen hmem hne
  let U : ℕ → Set (NSRSAmbient d) := fun n =>
    refinedSourceWindowNeighborhood data hclean howner commonWindow (centers n)
  have hzero : disjointifyCover U 0 = U 0 := disjointifyCover_zero_eq U
  have hcenterU : (centers 0 : NSRSAmbient d) ∈ U 0 :=
    (refinedSourceWindowNeighborhood_isOpen_mem data hclean howner
      commonWindow hopen hmem (centers 0)).2
  refine ⟨centers, hopenU, hmeas, hdisjoint, hcover, hsub, ?_, ?_⟩
  · rw [hzero]
    exact hopenU 0
  · rw [hzero]
    exact hcenterU

/-- Minimal datum to retain when the concrete cover is packaged into the
abstract continuous anchored allocation.  The preceding theorem constructs
it for label zero before the current packaging forgets `U`. -/
structure AffineFirstAmbientCellNeighborhood
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) : Prop where
  isOpen_zero : IsOpen (A.allocation.anchored.ambientCell 0)
  center_zero_mem : (A.allocation.anchored.center 0 : Plane) ∈
    A.allocation.anchored.ambientCell 0

/-- Disjointification cannot provide the same centred-neighbourhood property
for every label.  Repeating one open parent cell makes label one empty after
subtracting label zero, even though its declared centre belongs to its parent
set. -/
theorem repeated_open_cover_not_every_disjoint_cell_contains_center :
    ∃ (U : ℕ → Set Bool) (center : ℕ → Bool),
      (∀ n, IsOpen (U n)) ∧
      (∀ n, center n ∈ U n) ∧
      (Set.univ : Set Bool) ⊆ ⋃ n, U n ∧
      ¬ ∀ n, center n ∈ disjointifyCover U n := by
  let U : ℕ → Set Bool := fun _ => Set.univ
  let center : ℕ → Bool := fun _ => true
  refine ⟨U, center, ?_, ?_, ?_, ?_⟩
  · intro n
    exact isOpen_univ
  · intro n
    exact Set.mem_univ _
  · intro b hb
    exact Set.mem_iUnion.2 ⟨0, Set.mem_univ b⟩
  · intro hall
    have h := hall 1
    simp [U, center, disjointifyCover] at h

end
end VPSP.G2_2AffineFirstCellPhysicalBaseRetention20260924

#print axioms VPSP.G2_2AffineFirstCellPhysicalBaseRetention20260924.disjointifyCover_zero_eq
#print axioms VPSP.G2_2AffineFirstCellPhysicalBaseRetention20260924.exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre_firstCell_open_centered
#print axioms VPSP.G2_2AffineFirstCellPhysicalBaseRetention20260924.repeated_open_cover_not_every_disjoint_cell_contains_center

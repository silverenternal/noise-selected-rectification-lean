import Mathlib.Data.Set.Lattice

/-!
# Whole-region remainder does not imply cellwise remainder control

A complement estimate for the union of promoted cells does not determine the
complement of an individual cell.  This tiny finite countermodel records the
logical boundary behind the N3 fixed-cell caller.
-/
namespace VPSP.N3WholeRegionCellComplementObstruction20260926

open Set

/-- Two cells can cover the whole space while one cell still has a nonempty
    complement.  Hence a whole-region remainder theorem cannot be reused as a
    per-cell remainder theorem. -/
theorem whole_union_complement_empty_individual_complement_nonempty :
    ∃ (A B : Set Bool),
      (Set.univ \ (A ∪ B) = (∅ : Set Bool)) ∧
        (Set.univ \ A).Nonempty := by
  refine ⟨{false}, {true}, ?_, ?_⟩
  · ext x
    cases x <;> simp
  · refine ⟨true, ?_⟩
    simp

end VPSP.N3WholeRegionCellComplementObstruction20260926

#print axioms VPSP.N3WholeRegionCellComplementObstruction20260926.whole_union_complement_empty_individual_complement_nonempty

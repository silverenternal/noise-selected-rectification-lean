import Research.NoiseSelectedRectification.N3CellComplementDecomposition20260926

/-!
# N3 whole-region versus per-cell obstruction

A whole promoted-region complement estimate does not imply a fixed-cell
complement/gap estimate: other allocated cells may remain in the complement of
the chosen cell even when the promoted region has empty complement.
-/
namespace VPSP.N3WholeRegionPerCellObstruction20260926

open Set

/-- Two disjoint cells partition the promoted region.  The whole-region
    complement is empty, but the complement of the first cell is nonempty. -/
theorem whole_region_remainder_does_not_imply_cell_remainder_empty :
    ∃ (region cell₀ cell₁ cemetery : Set Bool),
      cell₀ ⊆ region ∧ cell₁ ⊆ region ∧ Disjoint cell₀ cell₁ ∧
      region ⊆ cell₀ ∪ cell₁ ∧ cemetery = regionᶜ ∧
      regionᶜ = (∅ : Set Bool) ∧ (region \ cell₀).Nonempty := by
  refine ⟨Set.univ, {false}, {true}, (Set.univ : Set Bool)ᶜ, ?_⟩
  refine ⟨by simp, by simp, ?_, ?_, by simp, by simp, ?_⟩
  · simp
  · intro x hx
    cases x <;> simp
  · simp [Set.Nonempty]


end VPSP.N3WholeRegionPerCellObstruction20260926

#print axioms VPSP.N3WholeRegionPerCellObstruction20260926.whole_region_remainder_does_not_imply_cell_remainder_empty

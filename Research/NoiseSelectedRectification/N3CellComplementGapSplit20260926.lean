import Research.NoiseSelectedRectification.N3CellComplementDecomposition20260926

/-!
# Cellwise remainder split against a promoted gap

The whole promoted-region gap controls only the cemetery part of an
individual cell's complement.  This file records the exact set-theoretic
split that remains: the complement of a selected cell is contained in the
promoted gap together with the other promoted cells.  It is a small but
typed bridge for callers which separately estimate the cross-cell tail.
-/

namespace VPSP.N3CellComplementGapSplit20260926

open Set
open VPSP.P1StratifiedActualPosteriorLaw

theorem compl_subset_gap_union_region_compl
    {α : Type*} (cell region gap : Set α)
    (hgap : regionᶜ ⊆ gap) :
    cellᶜ ⊆ gap ∪ (region \ cell) := by
  intro x hx
  by_cases hxr : x ∈ region
  · exact Or.inr ⟨hxr, hx⟩
  · exact Or.inl (hgap hxr)

/-- Allocation form: if the allocated union lies in a promoted region and the
    region complement is in the Gaussian gap, every cell remainder splits into
    the gap plus the cross-cell promoted remainder. -/
theorem compl_cell_subset_gap_union_cross_cells
    {Source : Type*} [MeasurableSpace Source]
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (n : ℕ) (region gap : Set Source)
    (hgap : regionᶜ ⊆ gap) :
    (Set.univ : Set Source) \ allocation.cell epsilon n ⊆
      gap ∪ (region \ allocation.cell epsilon n) := by
  intro x hx
  exact compl_subset_gap_union_region_compl
    (allocation.cell epsilon n) region gap
    hgap hx.2

/-- The cross-cell term in the allocation form is exactly the union of all
    other allocated cells when the promoted region is the allocated union. -/
theorem compl_cell_subset_gap_union_iUnion_cross_cells
    {Source : Type*} [MeasurableSpace Source]
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (n : ℕ) (gap : Set Source)
    (hgap : (⋃ i : ℕ, allocation.cell epsilon i)ᶜ ⊆ gap) :
    (Set.univ : Set Source) \ allocation.cell epsilon n ⊆
      gap ∪ ⋃ m : ℕ, (allocation.cell epsilon m \ allocation.cell epsilon n) := by
  intro x hx
  have hsplit := compl_cell_subset_gap_union_cross_cells allocation epsilon n
    (⋃ i : ℕ, allocation.cell epsilon i) gap hgap hx
  rcases hsplit with hgapx | hcross
  · exact Or.inl hgapx
  · rcases Set.mem_iUnion.mp hcross.1 with ⟨m, hm⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨m, ⟨hm, hcross.2⟩⟩)

end VPSP.N3CellComplementGapSplit20260926

#print axioms VPSP.N3CellComplementGapSplit20260926.compl_subset_gap_union_region_compl
#print axioms VPSP.N3CellComplementGapSplit20260926.compl_cell_subset_gap_union_cross_cells
#print axioms VPSP.N3CellComplementGapSplit20260926.compl_cell_subset_gap_union_iUnion_cross_cells

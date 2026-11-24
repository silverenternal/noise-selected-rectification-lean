import Research.NoiseSelectedRectification.P1StratifiedActualPosteriorLaw

/-!
# N3 cell-complement decomposition

For a literal `PhysicalTubeAllocation`, the complement of one allocated cell
splits exactly into the cemetery and the portions of all allocated cells other
than that cell.  This is a set-theoretic interface for cellwise N3 estimates:
the cemetery term can use the promoted Gaussian-gap bound, while the remaining
cross-cell term records the separate obligation for neighbouring cells.
-/
namespace VPSP.N3CellComplementDecomposition20260926

open Set
open VPSP.P1StratifiedActualPosteriorLaw

theorem compl_cell_eq_cemetery_union_cross_cells
    {Source : Type*} [MeasurableSpace Source]
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (n : ℕ) :
    (Set.univ : Set Source) \ allocation.cell epsilon n =
      allocation.cemetery epsilon ∪
        ⋃ m : ℕ, (allocation.cell epsilon m \ allocation.cell epsilon n) := by
  rw [allocation.cemetery_eq_compl_iUnion epsilon]
  ext x
  constructor
  · intro hx
    by_cases hU : x ∈ ⋃ m, allocation.cell epsilon m
    · right
      rcases Set.mem_iUnion.mp hU with ⟨m, hm⟩
      exact Set.mem_iUnion.mpr ⟨m, hm, hx.2⟩
    · exact Or.inl hU
  · intro hx
    rcases hx with hx | hx
    · refine ⟨by simp, ?_⟩
      intro hxn
      exact hx (Set.mem_iUnion.mpr ⟨n, hxn⟩)
    · rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
      exact ⟨by simp, hm.2⟩

end VPSP.N3CellComplementDecomposition20260926

#print axioms VPSP.N3CellComplementDecomposition20260926.compl_cell_eq_cemetery_union_cross_cells

import Research.NoiseSelectedRectification.N3CellComplementDecomposition20260926

/-!
# Finite-head and cemetery-only forms of the N3 cell complement

These are purely set-theoretic refinements of the literal allocation
decomposition.  The finite-head theorem requires an explicit support
hypothesis; it therefore does not silently turn a countable allocation into a
finite one.
-/
namespace VPSP.N3CellComplementFiniteHead20260926

open Set
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.N3CellComplementDecomposition20260926

theorem compl_cell_eq_cemetery_union_finset_cross_cells
    {Source : Type*} [MeasurableSpace Source]
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (n : ℕ) (s : Finset ℕ)
    (hsupport : ∀ m : ℕ,
      (allocation.cell epsilon m \ allocation.cell epsilon n) ≠ (∅ : Set Source) → m ∈ s) :
    (Set.univ : Set Source) \ allocation.cell epsilon n =
      allocation.cemetery epsilon ∪
        ⋃ m ∈ s, (allocation.cell epsilon m \ allocation.cell epsilon n) := by
  have hcross : (⋃ m : ℕ,
      (allocation.cell epsilon m \ allocation.cell epsilon n)) =
      ⋃ m ∈ s, (allocation.cell epsilon m \ allocation.cell epsilon n) := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
      by_cases hms : m ∈ s
      · exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hms, hm⟩⟩
      · have hempty : allocation.cell epsilon m \ allocation.cell epsilon n = (∅ : Set Source) := by
          by_contra hne
          exact hms (hsupport m hne)
        simpa [hempty] using hm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨m, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hms, hm⟩
      exact Set.mem_iUnion.mpr ⟨m, hm⟩
  rw [compl_cell_eq_cemetery_union_cross_cells allocation epsilon n, hcross]

theorem compl_cell_eq_cemetery_of_all_other_cells_empty
    {Source : Type*} [MeasurableSpace Source]
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (n : ℕ)
    (hzero : ∀ m : ℕ, m ≠ n → allocation.cell epsilon m = (∅ : Set Source)) :
    (Set.univ : Set Source) \ allocation.cell epsilon n = allocation.cemetery epsilon := by
  rw [compl_cell_eq_cemetery_union_cross_cells allocation epsilon n]
  apply Set.union_eq_left.mpr
  rintro x hx
  rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
  by_cases hmn : m = n
  · subst m
    exact (hm.2 hm.1).elim
  · rw [hzero m hmn] at hm
    exact (by simpa using hm.1)

end VPSP.N3CellComplementFiniteHead20260926

#print axioms VPSP.N3CellComplementFiniteHead20260926.compl_cell_eq_cemetery_union_finset_cross_cells
#print axioms VPSP.N3CellComplementFiniteHead20260926.compl_cell_eq_cemetery_of_all_other_cells_empty

import Research.NoiseSelectedRectification.N3CellComplementFiniteHead20260926

/-!
# N3 finite-head support necessity

The finite-head complement adapter requires a finite support hypothesis.  This
module gives an exact countable countermodel: for singleton cells indexed by
`ℕ`, every finite head misses a nonempty cross-cell piece.  Thus the finite
support premise cannot be erased merely from the countable allocation
interface.
-/
namespace VPSP.N3FiniteHeadSupportNecessity20260926

open Set

/-- Every finite head misses a nonempty singleton cross-cell away from cell `0`. -/
theorem exists_nonempty_cross_singleton_outside_finset
    (s : Finset ℕ) :
    ∃ m : ℕ, m ∉ s ∧ m ≠ 0 ∧ ({m} \ {0} : Set ℕ).Nonempty := by
  obtain ⟨m, hm⟩ := Finset.exists_notMem (s ∪ ({0} : Finset ℕ))
  have hms : m ∉ s := by
    intro h
    exact hm (Finset.mem_union_left _ h)
  have hm0 : m ≠ 0 := by
    intro h
    subst m
    exact hm (Finset.mem_union_right _ (by simp))
  refine ⟨m, hms, hm0, ?_⟩
  exact ⟨m, by simp [hm0]⟩

/-- No finite support can contain every nonempty cross-cell of the singleton
allocation `cell m = {m}` relative to the distinguished cell `{0}`. -/
theorem not_exists_finset_support_singleton_cross_cells :
    ¬ ∃ s : Finset ℕ, ∀ m : ℕ,
      ({m} \ {0} : Set ℕ).Nonempty → m ∈ s := by
  rintro ⟨s, hs⟩
  obtain ⟨m, hms, hm0, hcross⟩ :=
    exists_nonempty_cross_singleton_outside_finset s
  exact hms (hs m hcross)

end VPSP.N3FiniteHeadSupportNecessity20260926

#print axioms VPSP.N3FiniteHeadSupportNecessity20260926.exists_nonempty_cross_singleton_outside_finset
#print axioms VPSP.N3FiniteHeadSupportNecessity20260926.not_exists_finset_support_singleton_cross_cells

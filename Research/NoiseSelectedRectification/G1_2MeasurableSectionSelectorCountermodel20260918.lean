import Mathlib

/-!
# Measurable owner cells do not provide a measurable physical-base section

A finite two-point model isolates the missing G1-2 interface.  The allocated
cell and owner index are measurable, while the only natural section (the
identity) is not measurable for a trivial base sigma-algebra.  Thus cell
measurability and owner-index measurability alone cannot supply the measurable
physical-base selector needed for a coarea/image argument.
-/

namespace VPSP.G1_2MeasurableSectionSelectorCountermodel20260918

open Set MeasureTheory

noncomputable section

/-- The trivial sigma-algebra on a type. -/
@[reducible] def trivialMS (α : Type*) : MeasurableSpace α where
  MeasurableSet' := fun s => s = ∅ ∨ s = Set.univ
  measurableSet_empty := Or.inl rfl
  measurableSet_compl := by
    intro s hs
    rcases hs with rfl | rfl
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)
  measurableSet_iUnion := by
    intro f hf
    classical
    by_cases h : ∃ i, f i = Set.univ
    · right
      rcases h with ⟨i, hi⟩
      apply Set.eq_univ_of_univ_subset
      intro x _
      exact Set.mem_iUnion.mpr ⟨i, hi ▸ Set.mem_univ x⟩
    · left
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        have hfi : f i = ∅ := by
          rcases hf i with hfi | hfi
          · exact hfi
          · exact False.elim (h ⟨i, hfi⟩)
        exact False.elim (by simpa [hfi] using hxi)
      · intro hx
        exact False.elim (by simpa using hx)

abbrev baseMS : MeasurableSpace Bool := trivialMS Bool

/-- A cell can be measurable for the trivial base sigma-algebra. -/
theorem allocatedCell_measurable :
    @MeasurableSet Bool baseMS Set.univ := by
  exact Or.inr rfl

/-- A constant owner index is measurable even with a trivial base space. -/
theorem ownerIndex_measurable :
    @Measurable Bool Nat baseMS ⊤ (fun _ : Bool => 0) := by
  exact measurable_const

/-- The identity physical selector is not measurable for the trivial base. -/
theorem identityPhysicalSelector_not_measurable :
    ¬ @Measurable Bool Bool baseMS ⊤ id := by
  intro h
  have hp := h (t := ({true} : Set Bool))
    (MeasurableSpace.measurableSet_top : @MeasurableSet Bool ⊤ ({true} : Set Bool))
  have hp' : @MeasurableSet Bool baseMS ({true} : Set Bool) := by
    simpa using hp
  change ({true} : Set Bool) = ∅ ∨ ({true} : Set Bool) = Set.univ at hp'
  rcases hp' with hfalse | htrue
  · simpa using hfalse
  · have hfalse : (false : Bool) ∈ ({true} : Set Bool) := by
      rw [htrue]
      simp
    simpa using hfalse

/-- Combined countermodel: all supplied cell/index data are measurable, but
    the required physical-base selector remains unavailable. -/
theorem measurable_cell_and_owner_do_not_imply_section :
    (@MeasurableSet Bool baseMS Set.univ) ∧
      (@Measurable Bool Nat baseMS ⊤ (fun _ : Bool => 0)) ∧
      (¬ @Measurable Bool Bool baseMS ⊤ id) := by
  exact ⟨allocatedCell_measurable, ownerIndex_measurable,
    identityPhysicalSelector_not_measurable⟩

end
end VPSP.G1_2MeasurableSectionSelectorCountermodel20260918

#print axioms VPSP.G1_2MeasurableSectionSelectorCountermodel20260918.measurable_cell_and_owner_do_not_imply_section

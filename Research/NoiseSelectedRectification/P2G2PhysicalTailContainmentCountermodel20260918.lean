import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# Set-level obstruction to an unproved physical-tail containment

The subset-tail transport theorem accepts an arbitrary named `physicalTail`.
The NSR-S allocation definitions only produce the shifted union of allocated
cells; they do not define every possible named physical tail to be a subset
of that union.  This file gives a tiny measurable countermodel: the cells are
pairwise disjoint and cover `{0}`, while the named physical tail contains the
external point `1`.  Hence no containment can be inferred from cell
disjointness/measurability or from the mere existence of a shifted cell union.
-/

namespace VPSP.P2G2PhysicalTailContainmentCountermodel20260918

open Set

noncomputable section

/-- A one-point disjoint cell family. -/
def modelCell : ℕ → Set ℝ := fun i => if i = 0 then ({0} : Set ℝ) else ∅

/-- A named physical tail not tied to the cell family. -/
def modelPhysicalTail : ℕ → Set ℝ := fun _ => ({1} : Set ℝ)

theorem modelCell_measurable (i : ℕ) : MeasurableSet (modelCell i) := by
  unfold modelCell
  split_ifs <;> simp

theorem modelCell_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint modelCell) := by
  intro i j hij
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · exact (hij hj.symm).elim
    · rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      simp [modelCell, hj] at hxj
  · by_cases hj : j = 0
    · rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      simp [modelCell, hi] at hxi
    · rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      simp [modelCell, hi] at hxi

theorem modelCell_iUnion : (⋃ i, modelCell i) = ({0} : Set ℝ) := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
    by_cases hi : i = 0
    · simpa [modelCell, hi] using hxi
    · simp [modelCell, hi] at hxi
  · intro hx
    have h0 : (0 : ℝ) ∈ modelCell 0 := by simp [modelCell]
    have : x = 0 := by simpa using hx
    subst x
    exact Set.mem_iUnion.2 ⟨0, h0⟩

theorem modelPhysicalTail_not_subset_shifted_union :
    ¬ modelPhysicalTail 0 ⊆ ⋃ i : ℕ, modelCell (i + 0) := by
  intro hsubset
  have h1 : (1 : ℝ) ∈ modelPhysicalTail 0 := by simp [modelPhysicalTail]
  have h1' : (1 : ℝ) ∈ ⋃ i : ℕ, modelCell (i + 0) := hsubset h1
  rw [show (⋃ i : ℕ, modelCell (i + 0)) = ({0} : Set ℝ) by
    simp [modelCell_iUnion]] at h1'
  norm_num at h1'

end
end VPSP.P2G2PhysicalTailContainmentCountermodel20260918

#print axioms VPSP.P2G2PhysicalTailContainmentCountermodel20260918.modelPhysicalTail_not_subset_shifted_union

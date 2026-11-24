import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compact-core coverage gap for G1-2

The finite physical-rectangle cover extracted from a compact zero-fibre core
covers only that core.  The current NSR-S hypotheses provide no implication
from this fact to coverage of an arbitrary allocated zero-fibre piece.  The
following finite model isolates the missing logical implication: a compact
`K` is covered by a finite rectangle family, while a larger allocated set
contains a zero-fibre point outside that family.

This is a pure set-theoretic counterexample.  It is not an NSR-S instance and
therefore does not by itself refute a stronger, separately proved allocation
containment theorem.
-/

namespace VPSP.G1_2CompactCoreCoverageGapCounterexample20260918

open Set

noncomputable section

/-- The compact core retained by the local rectangle-cover theorem. -/
def K : Set ℝ := ({0} : Set ℝ)

/-- A larger allocated ambient piece. -/
def A : Set ℝ := ({0, 1} : Set ℝ)

/-- The model zero fibre. -/
def Z : Set ℝ := Set.univ

/-- A finite rectangle family, represented by one nonempty member. -/
def R : ℕ → Set ℝ
  | 0 => ({0} : Set ℝ)
  | _ + 1 => ∅

 theorem isCompact_K : IsCompact K := by
  simp [K]

 theorem K_subset_zeroFibre : K ⊆ Z := by
  simp [K, Z]

 theorem K_subset_finite_rectangle_union :
    K ⊆ ⋃ n ∈ (Finset.range 1 : Set ℕ), R n := by
  intro x hx
  have hx0 : x = 0 := by simpa [K] using hx
  subst x
  refine Set.mem_iUnion.2 ⟨0, ?_⟩
  refine Set.mem_iUnion.2 ⟨by simp, ?_⟩
  simp [R]

 theorem allocated_zeroFibre_not_subset_finite_rectangle_union :
    ¬ (A ∩ Z ⊆ ⋃ n ∈ (Finset.range 1 : Set ℕ), R n) := by
  intro h
  have hone : (1 : ℝ) ∈ A ∩ Z := by
    constructor <;> simp [A, Z]
  have hone' : (1 : ℝ) ∈ ⋃ n ∈ (Finset.range 1 : Set ℕ), R n := h hone
  rcases Set.mem_iUnion.1 hone' with ⟨n, hn⟩
  rcases Set.mem_iUnion.1 hn with ⟨hnrange, hnR⟩
  have hnzero : n = 0 := by simpa using hnrange
  subst n
  simp [R] at hnR

/-- The exact failed inference used by the compact-core route. -/
theorem compact_core_cover_does_not_imply_allocated_zeroFibre_cover :
    ∃ (K A Z : Set ℝ) (R : ℕ → Set ℝ),
      IsCompact K ∧ K ⊆ Z ∧
      K ⊆ ⋃ n ∈ (Finset.range 1 : Set ℕ), R n ∧
      ¬ (A ∩ Z ⊆ ⋃ n ∈ (Finset.range 1 : Set ℕ), R n) := by
  exact ⟨K, A, Z, R, isCompact_K, K_subset_zeroFibre,
    K_subset_finite_rectangle_union,
    allocated_zeroFibre_not_subset_finite_rectangle_union⟩

end
end VPSP.G1_2CompactCoreCoverageGapCounterexample20260918

#print axioms VPSP.G1_2CompactCoreCoverageGapCounterexample20260918.isCompact_K
#print axioms VPSP.G1_2CompactCoreCoverageGapCounterexample20260918.K_subset_zeroFibre
#print axioms VPSP.G1_2CompactCoreCoverageGapCounterexample20260918.K_subset_finite_rectangle_union
#print axioms VPSP.G1_2CompactCoreCoverageGapCounterexample20260918.allocated_zeroFibre_not_subset_finite_rectangle_union
#print axioms VPSP.G1_2CompactCoreCoverageGapCounterexample20260918.compact_core_cover_does_not_imply_allocated_zeroFibre_cover

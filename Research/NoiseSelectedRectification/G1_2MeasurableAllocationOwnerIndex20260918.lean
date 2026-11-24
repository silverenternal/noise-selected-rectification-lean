import Research.NoiseSelectedRectification.G1_2FiniteImageCoverDisjointificationAtom20260918

/-!
# Measurable owner index for a countable disjoint allocation

A countable measurable allocation admits a canonical first-hit owner map on its
allocated union.  This is the weakest ambient-to-base incidence map available
without a measurable structure on the source-label type: the codomain is the
allocation index `ℕ`, while source labels remain attached to each index.
-/
namespace VPSP.G1_2MeasurableAllocationOwnerIndex20260918

open MeasureTheory Set

noncomputable section

open Classical

variable {X : Type*} [MeasurableSpace X]

/-- The allocated union of a countable family of sets. -/
def allocationUnion (A : ℕ → Set X) : Set X := ⋃ n, A n

/-- First allocated index of a point in the allocated union. -/
noncomputable def allocationOwnerIndex (A : ℕ → Set X)
    (x : allocationUnion A) : ℕ :=
  Nat.find (show ∃ n, x.1 ∈ A n by
    rcases Set.mem_iUnion.1 x.2 with ⟨n, hn⟩
    exact ⟨n, hn⟩)

private theorem allocationOwnerIndex_spec (A : ℕ → Set X)
    (x : allocationUnion A) : x.1 ∈ A (allocationOwnerIndex A x) := by
  unfold allocationOwnerIndex
  exact Nat.find_spec (show ∃ n, x.1 ∈ A n by
    rcases Set.mem_iUnion.1 x.2 with ⟨n, hn⟩
    exact ⟨n, hn⟩)

/-- The first-hit owner index is measurable when every allocated layer is
measurable.  This is a direct `Nat.find` selector and adds no measurable
selection axiom. -/
theorem measurable_allocationOwnerIndex
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)) :
    Measurable (allocationOwnerIndex A) := by
  classical
  let hp : ∀ (x : allocationUnion A), ∃ n, x.1 ∈ A n := by
    intro x
    rcases Set.mem_iUnion.1 x.2 with ⟨n, hn⟩
    exact ⟨n, hn⟩
  let hm : ∀ n : ℕ, MeasurableSet {x : allocationUnion A | x.1 ∈ A n} := by
    intro n
    exact (hA n).preimage measurable_subtype_coe
  have h := measurable_find (p := fun (x : allocationUnion A) (n : ℕ) => x.1 ∈ A n) hp hm
  have heq : allocationOwnerIndex A = (fun x : allocationUnion A =>
      Nat.find (show ∃ n, x.1 ∈ A n by exact hp x)) := by
    funext x
    unfold allocationOwnerIndex
    congr
  rw [heq]
  exact h

/-- Membership in the owner-index fibre is exactly membership in the
corresponding allocated layer, provided the layers are pairwise disjoint. -/
theorem allocationOwnerIndex_eq_iff_mem
    (A : ℕ → Set X)
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (x : allocationUnion A) (n : ℕ) :
    allocationOwnerIndex A x = n ↔ x.1 ∈ A n := by
  constructor
  · intro hidx
    simpa [hidx] using allocationOwnerIndex_spec A x
  · intro hmem
    by_contra hne
    have hne' : allocationOwnerIndex A x ≠ n := hne
    have hdis := hdisj hne'
    have hleft : x.1 ∈ A (allocationOwnerIndex A x) := allocationOwnerIndex_spec A x
    exact (Set.disjoint_left.1 hdis) hleft hmem

/-- The first-hit owner map has measurable fibres equal to the disjoint
allocation cells. -/
theorem measurableSet_preimage_allocationOwnerIndex
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (n : ℕ) :
    MeasurableSet ((allocationOwnerIndex A) ⁻¹' ({n} : Set ℕ)) := by
  exact (measurable_allocationOwnerIndex A hA) (MeasurableSet.singleton n)

end
end VPSP.G1_2MeasurableAllocationOwnerIndex20260918

#print axioms VPSP.G1_2MeasurableAllocationOwnerIndex20260918.measurable_allocationOwnerIndex
#print axioms VPSP.G1_2MeasurableAllocationOwnerIndex20260918.allocationOwnerIndex_eq_iff_mem

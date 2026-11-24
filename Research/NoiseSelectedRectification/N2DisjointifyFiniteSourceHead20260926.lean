import Research.NoiseSelectedRectification.P2NSRSCountableOwnershipCover

/-! A finite raw-source head is absorbed by an initial head of its
least-index disjointification. -/

namespace VPSP.N2DisjointifyFiniteSourceHead20260926

open Set VPSP.P2NSRSCountableOwnershipCover

/-- Every point of raw source `n` is owned by some selected cell of index at
most `n`. -/
theorem raw_source_mem_selected_prefix {X : Type*}
    (U : ℕ → Set X) (n : ℕ) {x : X} (hx : x ∈ U n) :
    ∃ k ≤ n, x ∈ disjointifyCover U k := by
  classical
  let p : ℕ → Prop := fun k => x ∈ U k
  have hp : ∃ k, p k := ⟨n, hx⟩
  let k := Nat.find hp
  have hk : k ≤ n := Nat.find_min' hp hx
  refine ⟨k, hk, ⟨Nat.find_spec hp, ?_⟩⟩
  intro hprev
  rcases Set.mem_iUnion.mp hprev with ⟨j, hj⟩
  rcases Set.mem_iUnion.mp hj with ⟨hjrange, hjU⟩
  have hjlt : j < k := Finset.mem_range.mp hjrange
  exact (Nat.not_lt_of_ge (Nat.find_min' hp hjU)) hjlt

/-- A finite raw-source subcover may be replaced by a finite initial head of
the actual selected allocation, without changing the underlying cells. -/
theorem finite_source_head_subset_selected_prefix {X : Type*}
    (U : ℕ → Set X) (head : Finset ℕ) :
    (⋃ n ∈ head, U n) ⊆
      ⋃ k ∈ Finset.range (head.sup id + 1), disjointifyCover U k := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  rcases Set.mem_iUnion.mp hn with ⟨hnhead, hnU⟩
  obtain ⟨k, hkn, hkcell⟩ := raw_source_mem_selected_prefix U n hnU
  refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨?_, hkcell⟩⟩
  apply Finset.mem_range.mpr
  exact lt_of_le_of_lt hkn (Nat.lt_succ_of_le (Finset.le_sup (f := id) hnhead))

end VPSP.N2DisjointifyFiniteSourceHead20260926

#print axioms VPSP.N2DisjointifyFiniteSourceHead20260926.finite_source_head_subset_selected_prefix

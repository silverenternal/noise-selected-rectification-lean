import Mathlib

/-!
# Finite image-cover disjointification

This generic atom isolates the combinatorial step that is still missing from
the NSR-S allocation route: once a finite family of allocated sets has an
explicit image witness and covers a target, least-index disjointification
preserves image containment and gives exact finite reassembly.  It does not
construct the image witnesses from NSR-S geometry.
-/

namespace VPSP.G1_2FiniteImageCoverDisjointificationAtom

open Set

noncomputable section

variable {X Y : Type*}

def leastPiece (A : ℕ → Set X) (i : ℕ) : Set X :=
  A i \ ⋃ j ∈ Finset.range i, A j

theorem leastPiece_subset (A : ℕ → Set X) (i : ℕ) :
    leastPiece A i ⊆ A i := by
  intro x hx
  exact hx.1

theorem leastPiece_pairwiseDisjoint (A : ℕ → Set X) :
    Pairwise (Function.onFun Disjoint (fun i => leastPiece A i)) := by
  intro i j hij
  by_cases hlt : i < j
  · refine Set.disjoint_left.2 ?_
    intro x hxi hxj
    have hxi_j : x ∈ ⋃ k ∈ Finset.range j, A k := by
      refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hlt, hxi.1⟩⟩
    exact hxj.2 hxi_j
  · have hlt' : j < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hij)
    refine Set.disjoint_left.2 ?_
    intro x hxi hxj
    have hxj_i : x ∈ ⋃ k ∈ Finset.range i, A k := by
      refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hlt', hxj.1⟩⟩
    exact hxi.2 hxj_i

theorem leastPiece_subset_image
    (A : ℕ → Set X) (f : ℕ → Y → X) (W : ℕ → Set Y)
    (himage : ∀ i, A i ⊆ f i '' W i) (i : ℕ) :
    leastPiece A i ⊆ f i '' W i := by
  exact (leastPiece_subset A i).trans (himage i)

theorem mem_iUnion_leastPiece_of_mem_iUnion
    (A : ℕ → Set X) {x : X} (hx : x ∈ ⋃ i, A i) :
    x ∈ ⋃ i, leastPiece A i := by
  classical
  rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
  let p : ℕ → Prop := fun n => x ∈ A n
  have hex : ∃ n, p n := ⟨i, hxi⟩
  let n := Nat.find hex
  have hn : x ∈ A n := Nat.find_spec hex
  have hprev : x ∉ ⋃ j ∈ Finset.range n, A j := by
    intro hbad
    rcases Set.mem_iUnion.1 hbad with ⟨j, hj⟩
    rcases Set.mem_iUnion.1 hj with ⟨hjlt, hjA⟩
    have hnj : n ≤ j := Nat.find_min' hex hjA
    exact (Nat.not_le_of_lt (Finset.mem_range.mp hjlt)) hnj
  exact Set.mem_iUnion.2 ⟨n, ⟨hn, hprev⟩⟩

theorem iUnion_leastPiece_eq_iUnion (A : ℕ → Set X) :
    (⋃ i, leastPiece A i) = ⋃ i, A i := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
    exact Set.mem_iUnion.2 ⟨i, (leastPiece_subset A i) hxi⟩
  · intro x hx
    exact mem_iUnion_leastPiece_of_mem_iUnion A hx

end
end VPSP.G1_2FiniteImageCoverDisjointificationAtom

#print axioms VPSP.G1_2FiniteImageCoverDisjointificationAtom.leastPiece_pairwiseDisjoint
#print axioms VPSP.G1_2FiniteImageCoverDisjointificationAtom.iUnion_leastPiece_eq_iUnion

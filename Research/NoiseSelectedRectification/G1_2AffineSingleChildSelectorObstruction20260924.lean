import Research.NoiseSelectedRectification.G1_2AnchoredCanonicalJointRefinementAlgebra20260924

/-!
# One-child selector obstruction for affine joint refinement

The affine joint bridge supplies a pairwise-disjoint canonical cover of every
anchored image.  This finite set model proves that those facts do not imply a
single canonical child contains an anchored image: one anchored image may meet
two distinct children.  It is an interface countermodel, not an assertion
about the concrete affine allocation.
-/

namespace VPSP.G1_2AffineSingleChildSelectorObstruction20260924

open Set
open VPSP.G1_2AnchoredCanonicalJointRefinementAlgebra20260924

noncomputable section

/-- One nonempty anchored image. -/
def anchored (i : ℕ) : Set Bool := if i = 0 then univ else ∅

/-- A pairwise-disjoint canonical family which splits that image in two. -/
def canonical (k : ℕ) : Set Bool :=
  if k = 0 then {false} else if k = 1 then {true} else ∅

/-- The literal image map used by the countermodel. -/
def slice : Bool → Bool := id

theorem pairwiseDisjoint_canonical : Pairwise (Function.onFun Disjoint canonical) := by
  intro k l hkl
  simp only [Function.onFun]
  by_cases hk : k = 0
  · subst k
    by_cases hl : l = 1
    · subst l
      simp [canonical]
    · have hl0 : l ≠ 0 := by simpa using hkl.symm
      simp [canonical, hl, hl0]
  · by_cases hk1 : k = 1
    · subst k
      by_cases hl : l = 0
      · subst l
        simp [canonical]
      · have hl1 : l ≠ 1 := by simpa using hkl.symm
        simp [canonical, hl, hl1]
    · simp [canonical, hk, hk1]

theorem image_anchored_zero_eq_iUnion_canonical :
    slice '' anchored 0 = ⋃ k, canonical k := by
  ext b
  cases b
  · constructor
    · intro _
      exact Set.mem_iUnion.mpr ⟨0, by simp [canonical]⟩
    · intro _
      simp [slice, anchored]
  · constructor
    · intro _
      exact Set.mem_iUnion.mpr ⟨1, by simp [canonical]⟩
    · intro _
      simp [slice, anchored]

/-- No choice of one canonical index can retain the full nonempty anchored
image.  Equivalently, its joint cells necessarily split the anchored cell. -/
theorem not_exists_single_child_selector :
    ¬ ∃ selector : ℕ → ℕ, ∀ i,
      jointCell anchored slice canonical (i, selector i) = anchored i := by
  rintro ⟨selector, hselector⟩
  have hzero := hselector 0
  have hfalse : false ∈ canonical (selector 0) := by
    have : false ∈ jointCell anchored slice canonical (0, selector 0) := by
      rw [hzero]
      simp [anchored]
    exact this.2
  have htrue : true ∈ canonical (selector 0) := by
    have : true ∈ jointCell anchored slice canonical (0, selector 0) := by
      rw [hzero]
      simp [anchored]
    exact this.2
  by_cases hk0 : selector 0 = 0
  · simp [canonical, hk0] at htrue
  · by_cases hk1 : selector 0 = 1
    · simp [canonical, hk1] at hfalse
    · simp [canonical, hk1] at hfalse
      exact hk0 hfalse

/-- Exact boundary used by the affine bridge: pairwise-disjoint union
reassembly of an actual image does not create a same-child selector. -/
theorem pairwise_cover_does_not_imply_single_child_selector :
    Pairwise (Function.onFun Disjoint canonical) ∧
      slice '' anchored 0 = ⋃ k, canonical k ∧
      ¬ ∃ selector : ℕ → ℕ, ∀ i,
        jointCell anchored slice canonical (i, selector i) = anchored i := by
  exact ⟨pairwiseDisjoint_canonical, image_anchored_zero_eq_iUnion_canonical,
    not_exists_single_child_selector⟩

end
end VPSP.G1_2AffineSingleChildSelectorObstruction20260924

#print axioms VPSP.G1_2AffineSingleChildSelectorObstruction20260924.pairwise_cover_does_not_imply_single_child_selector

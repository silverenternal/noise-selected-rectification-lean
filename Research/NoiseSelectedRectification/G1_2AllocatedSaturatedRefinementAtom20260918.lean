import Research.NoiseSelectedRectification.P1SaturatedTubeTrace

/-!
# Saturated refinement: the exact exclusion mechanism

The least-index ambient allocation does not preserve normal saturation.  This
small atom records the strongest conclusion available once saturation is made
an explicit geometric refinement: an allocated descendant has a nonempty own
zero-normal slice exactly when its base cell is nonempty, and injectivity plus
pairwise-disjoint base cells prevent repeated physical charges.

The hypotheses are intentionally explicit.  They are not supplied by the
current NSR-S allocation; consequently this file is a conditional refinement
interface rather than a parent-gate result.
-/

namespace VPSP.G1_2AllocatedSaturatedRefinementAtom

open Set
open VPSP.P1SaturatedTubeTrace

noncomputable section

variable {S V X : Type*}

def zeroNormalSliceImage (chart : S × V → X) (cell : ℕ → Set S)
    (i : ℕ) (v₀ : V) : Set X :=
  chart '' (cell i ×ˢ ({v₀} : Set V))

theorem zeroNormalSliceImage_nonempty_iff
    (chart : S × V → X) (cell : ℕ → Set S)
    (i : ℕ) (v₀ : V) :
    (zeroNormalSliceImage chart cell i v₀).Nonempty ↔ (cell i).Nonempty := by
  constructor
  · rintro ⟨z, ⟨p, hp, rfl⟩⟩
    exact ⟨p.1, hp.1⟩
  · rintro ⟨s, hs⟩
    exact ⟨chart (s, v₀), ⟨(s, v₀), ⟨hs, by simp⟩, rfl⟩⟩

theorem zeroNormalSliceImage_subset_saturatedTubeImage
    (chart : S × V → X) (cell : ℕ → Set S)
    (i : ℕ) (v₀ : V) :
    zeroNormalSliceImage chart cell i v₀ ⊆ saturatedTubeImage chart cell i := by
  rintro z ⟨p, hp, rfl⟩
  exact ⟨p, ⟨hp.1, Set.mem_univ p.2⟩, rfl⟩

theorem pairwiseDisjoint_zeroNormalSliceImage_at
    (chart : S × V → X) (hinj : Function.Injective chart)
    (cell : ℕ → Set S)
    (hcell : Pairwise (Function.onFun Disjoint cell)) (v₀ : V) :
    Pairwise (Function.onFun Disjoint
      (fun i => zeroNormalSliceImage chart cell i v₀)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro z hzi hzj
  rcases hzi with ⟨pi, hpi, hcharti⟩
  rcases hzj with ⟨pj, hpj, hchartj⟩
  have hp : pi = pj := hinj (hcharti.trans hchartj.symm)
  have hbase : pi.1 ∈ cell i ∧ pi.1 ∈ cell j := by
    subst pj
    exact ⟨hpi.1, hpj.1⟩
  exact Set.disjoint_left.1 (hcell hij) hbase.1 hbase.2

end
end VPSP.G1_2AllocatedSaturatedRefinementAtom

#print axioms VPSP.G1_2AllocatedSaturatedRefinementAtom.zeroNormalSliceImage_nonempty_iff
#print axioms VPSP.G1_2AllocatedSaturatedRefinementAtom.zeroNormalSliceImage_subset_saturatedTubeImage
#print axioms VPSP.G1_2AllocatedSaturatedRefinementAtom.pairwiseDisjoint_zeroNormalSliceImage_at

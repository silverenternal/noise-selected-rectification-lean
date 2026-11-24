import Mathlib

/-!
# N1 cross-indexed allocation-multiplicity obstruction

The canonical slice-charge sequence can be summable while a cross-indexed
family bounded termwise by its retained canonical child charge is not
summable.  Thus the `i` index in the affine `(i, k)` charge theorem needs its
own incidence/reassembly control before that theorem can feed a global N1
tail argument.

This is an abstract countable-family countermodel.  It is not an NSR-S
counterexample and proves no coarea, posterior, or global tail claim.
-/

namespace VPSP.N1CrossIndexedMultiplicityObstruction20260924

open scoped BigOperators

/-- A one-child canonical budget: finite, hence summable. -/
def canonicalCharge (k : ℕ) : ℝ := if k = 0 then 1 else 0

/-- Each anchored index repeats the same charge of its retained child. -/
def crossIndexedCharge (p : ℕ × ℕ) : ℝ := canonicalCharge p.2

theorem summable_canonicalCharge : Summable canonicalCharge := by
  apply summable_of_hasFiniteSupport
  refine (Set.finite_singleton 0).subset ?_
  intro k hk
  simp only [Function.mem_support] at hk
  by_cases hk0 : k = 0
  · simp [hk0]
  · exfalso
    apply hk
    simp [canonicalCharge, hk0]

/-- The literal shape of the source-side inequality available after retaining
the `(anchored, canonical)` index: every cross term is bounded by its child
charge. -/
theorem crossIndexedCharge_le_canonicalCharge (i k : ℕ) :
    crossIndexedCharge (i, k) ≤ canonicalCharge k := by
  rfl

/-- The two preceding facts cannot control the double allocation sum: child
`0` is charged once for every anchored index. -/
theorem not_summable_crossIndexedCharge : ¬ Summable crossIndexedCharge := by
  intro hsum
  have hinj : Function.Injective (fun i : ℕ => ((i, 0) : ℕ × ℕ)) := by
    intro i j hij
    simpa using congrArg Prod.fst hij
  have hones : Summable (fun _i : ℕ => (1 : ℝ)) := by
    have hrestricted : Summable (fun i : ℕ => crossIndexedCharge (i, 0)) := by
      exact hsum.comp_injective hinj
    simpa [crossIndexedCharge, canonicalCharge] using hrestricted
  have hzero : (1 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hones.tendsto_atTop_zero
  norm_num at hzero

end VPSP.N1CrossIndexedMultiplicityObstruction20260924

#print axioms VPSP.N1CrossIndexedMultiplicityObstruction20260924.summable_canonicalCharge
#print axioms VPSP.N1CrossIndexedMultiplicityObstruction20260924.crossIndexedCharge_le_canonicalCharge
#print axioms VPSP.N1CrossIndexedMultiplicityObstruction20260924.not_summable_crossIndexedCharge

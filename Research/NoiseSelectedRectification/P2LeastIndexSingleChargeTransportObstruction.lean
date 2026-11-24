import Research.NoiseSelectedRectification.P2FiniteLeastIndexAllocationObstruction

/-!
# Single-charge transport obstruction for least-index allocation

The finite least-index example has a stronger failure than the disappearance
of the later cell's own zero slice.  Even if a charge is allowed to move
across cells, a one-use tangent-base redistribution cannot make both cells
normal-saturated: the first and later allocated cells both require the same
tangent base point.  Thus a product-saturated, single-charge repair is not a
set-theoretic consequence of canonical disjointification.
-/

namespace VPSP.P2LeastIndexSingleChargeTransportObstruction

open Set
open VPSP.P2FiniteLeastIndexAllocationObstruction

noncomputable section

/-- No disjoint pair of tangent bases can saturate both cells in the finite
least-index example.  The first cell requires tangent coordinate `0` at
normal coordinate `0`; the later cell requires the same tangent coordinate at
normal coordinate `3/2`. -/
theorem not_exists_disjoint_tangentBases_saturating_U0_D1 :
    ¬ ∃ B0 B1 : Set ℝ, Disjoint B0 B1 ∧
      U0 ⊆ B0 ×ˢ (univ : Set ℝ) ∧
      D1 ⊆ B1 ×ˢ (univ : Set ℝ) := by
  rintro ⟨B0, B1, hdisjoint, hU0, hD1⟩
  have hz0 : (0, 0) ∈ U0 := by
    constructor <;> norm_num [U0]
  have hz1 : (0, 3 / 2) ∈ D1 := by
    refine ⟨?_, ?_⟩
    · constructor <;> norm_num [U1]
    · intro hU0at
      have hsecond : (1 : ℝ) ≤ 3 / 2 := by norm_num
      exact (not_lt_of_ge hsecond) hU0at.2.2
  have hbase0 : (0 : ℝ) ∈ B0 := (hU0 hz0).1
  have hbase1 : (0 : ℝ) ∈ B1 := (hD1 hz1).1
  exact Set.disjoint_left.1 hdisjoint hbase0 hbase1

end
end VPSP.P2LeastIndexSingleChargeTransportObstruction

#print axioms VPSP.P2LeastIndexSingleChargeTransportObstruction.not_exists_disjoint_tangentBases_saturating_U0_D1

import Research.NoiseSelectedRectification.N2MultiplicityWeightedGqBudget20260925

namespace VPSP.N2FiniteHeadOwnerBudget20260926

open Set
open scoped BigOperators ENNReal

noncomputable section

/-- A finite head admits a uniform, head-dependent owner budget without any
label injectivity.  This is a bookkeeping lemma for head/tail arguments; the
factor is the head cardinality and is not a global multiplicity bound. -/
theorem finset_sum_le_card_mul_owner_tsum
    {ι : Type*} [Countable ι]
    (head : Finset ℕ)
    (label : ℕ → ι)
    (sliceMass : ℕ → ℝ≥0∞)
    (ownerMass : ι → ℝ≥0∞)
    (hbound : ∀ n ∈ head, sliceMass n ≤ ownerMass (label n)) :
    head.sum sliceMass ≤ (head.card : ℝ≥0∞) * (∑' alpha, ownerMass alpha) := by
  calc
    head.sum sliceMass ≤ head.sum (fun n => ownerMass (label n)) :=
      Finset.sum_le_sum hbound
    _ ≤ head.card • (∑' alpha, ownerMass alpha) := by
      apply Finset.sum_le_card_nsmul
      intro n hn
      exact ENNReal.le_tsum (label n)
    _ = (head.card : ℝ≥0∞) * (∑' alpha, ownerMass alpha) := by
      rw [nsmul_eq_mul]

end
end VPSP.N2FiniteHeadOwnerBudget20260926

#print axioms VPSP.N2FiniteHeadOwnerBudget20260926.finset_sum_le_card_mul_owner_tsum

import Research.NoiseSelectedRectification.N2VariableLocalConstantTail20260926

/-!
# Finite local Jacobian bounds do not preserve a countable owner budget

The F-derived area argument supplies a finite constant on each local slice.
This does not turn an unweighted countable `G_q` budget into the weighted
budget required by the variable-local-constant physical tail theorem.
The dyadic example is exact: source charges are summable, every local
constant is finite, but every weighted charge equals one.
-/

namespace VPSP.N2LocalJacobianWeightedBudgetObstruction20260926

open scoped ENNReal BigOperators

private noncomputable def localConstant (n : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ n

private noncomputable def ownerCharge (n : ℕ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ n

/-- All constants in the countermodel are individually finite. -/
theorem localConstant_ne_top (n : ℕ) : localConstant n ≠ ∞ := by
  simp [localConstant]

/-- The original countable owner budget is exactly two. -/
theorem ownerCharge_tsum_eq_two : (∑' n : ℕ, ownerCharge n) = 2 := by
  simp [ownerCharge]

/-- In particular, the original countable owner budget is finite. -/
theorem ownerCharge_tsum_ne_top : (∑' n : ℕ, ownerCharge n) ≠ ∞ := by
  rw [ownerCharge_tsum_eq_two]
  norm_num

/-- Despite finite local constants and a finite owner budget, the weighted
budget needed for physical finite heads is infinite. -/
theorem weighted_ownerCharge_tsum_eq_top :
    (∑' n : ℕ, localConstant n * ownerCharge n) = ∞ := by
  simp [localConstant, ownerCharge, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]

/-- The exact failed implication, packaged so that caller audits cannot infer
weighted summability merely from local finiteness and an owner budget. -/
theorem finite_local_constants_and_owner_budget_do_not_force_weighted_budget :
    (∀ n, localConstant n ≠ ∞) ∧
    (∑' n : ℕ, ownerCharge n) ≠ ∞ ∧
    (∑' n : ℕ, localConstant n * ownerCharge n) = ∞ := by
  exact ⟨localConstant_ne_top, ownerCharge_tsum_ne_top,
    weighted_ownerCharge_tsum_eq_top⟩

end VPSP.N2LocalJacobianWeightedBudgetObstruction20260926

#print axioms VPSP.N2LocalJacobianWeightedBudgetObstruction20260926.finite_local_constants_and_owner_budget_do_not_force_weighted_budget

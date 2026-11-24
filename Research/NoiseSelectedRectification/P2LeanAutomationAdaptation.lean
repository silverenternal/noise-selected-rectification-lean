import Research.NoiseSelectedRectification.P2UniformCellIntegralBudget

namespace VPSP.P2LeanAutomationAdaptation
open scoped ENNReal
open VPSP.P2UniformCellIntegralBudget
noncomputable section

/-! A small downstream composition used by the execution ledger.  The proof was
    discovered with `exact?` for the library inequality and closed by `aesop`.
    It intentionally exposes the abstract-budget boundary. -/
theorem normalized_cell_tail_lt_of_budget_tail
    {ι : Type*} [Countable ι] (P : Spec ι) (ε : ℝ)
    (hε : 0 < ε) (hsmall : ε < P.epsilonMax) (head : Finset ι)
    {δ : ℝ≥0∞}
    (hδ : (∑' i : {i // i ∉ head}, P.budget i) < δ) :
    (∑' i : {i // i ∉ head}, P.mass ε i) < δ := by
  exact lt_of_le_of_lt
    (normalized_cell_tail_le_budget_tail P ε hε hsmall head) hδ

#print axioms normalized_cell_tail_lt_of_budget_tail
end
end VPSP.P2LeanAutomationAdaptation

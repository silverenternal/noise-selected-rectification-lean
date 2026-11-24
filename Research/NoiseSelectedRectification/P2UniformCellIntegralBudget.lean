import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
namespace VPSP.P2UniformCellIntegralBudget
open scoped ENNReal
noncomputable section
structure Spec (ι : Type*) [Countable ι] where
  epsilonMax : ℝ
  epsilonMax_pos : 0 < epsilonMax
  budget : ι → ℝ≥0∞
  budget_finite : (∑' i, budget i) ≠ ∞
  mass : ℝ → ι → ℝ≥0∞
  mass_le_budget : ∀ ε, 0 < ε → ε < epsilonMax → ∀ i, mass ε i ≤ budget i

theorem exists_finset_uniform_tail_lt {ι : Type*} [Countable ι] (P : Spec ι) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ ε, 0 < ε → ε < P.epsilonMax →
      (∑' i : {i // i ∉ head}, P.mass ε i) < δ := by
  have htendsto := ENNReal.tendsto_tsum_compl_atTop_zero P.budget_finite
  obtain ⟨head, hhead⟩ := (htendsto.eventually (gt_mem_nhds hδ)).exists
  refine ⟨head, fun ε hε hsmall => lt_of_le_of_lt ?_ hhead⟩
  apply ENNReal.tsum_le_tsum
  intro i
  exact P.mass_le_budget ε hε hsmall i

theorem normalized_cell_tail_le_budget_tail {ι : Type*} [Countable ι] (P : Spec ι) (ε : ℝ)
    (hε : 0 < ε) (hsmall : ε < P.epsilonMax) (head : Finset ι) :
    (∑' i : {i // i ∉ head}, P.mass ε i) ≤
      ∑' i : {i // i ∉ head}, P.budget i := by
  apply ENNReal.tsum_le_tsum
  exact fun i => P.mass_le_budget ε hε hsmall i
#print axioms Spec
#print axioms exists_finset_uniform_tail_lt
#print axioms normalized_cell_tail_le_budget_tail
end
end VPSP.P2UniformCellIntegralBudget

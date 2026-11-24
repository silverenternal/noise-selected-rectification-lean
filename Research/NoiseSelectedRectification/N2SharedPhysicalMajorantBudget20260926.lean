import Research.NoiseSelectedRectification.N2SharedPhysicalMajorantTail20260926

/-!
# One-budget adapter for a shared physical majorant

The shared-tail consumer is naturally stated with the doubled envelope
`2 * majorant`.  Physical `Spec` certificates, however, expose only the
single finite owner budget.  This file proves the finite ENNReal scaling
bridge and composes it with the shared-tail theorem.  No geometric transport,
cell-image identification, or domination certificate is inferred here.
-/
namespace VPSP.N2SharedPhysicalMajorantBudget20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.N2SharedPhysicalMajorantTail20260926

noncomputable section

variable {X ι A : Type*} [MeasurableSpace X] [Countable ι]
variable {μ : Measure X}

/-- Finiteness of one physical majorant budget is preserved after doubling
its integrand.  The statement is deliberately ENNReal-valued so that it can
be consumed by the common two-family tail theorem without a `toReal` step. -/
theorem two_mul_majorant_budget_ne_top
    {cell : ι → Set X} {majorant : ι → X → ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cell i)) ≠ ∞) :
    (∑' i, ∫⁻ x, (2 : ℝ≥0∞) * majorant i x
      ∂μ.restrict (cell i)) ≠ ∞ := by
  have heq :
      (∑' i, ∫⁻ x, (2 : ℝ≥0∞) * majorant i x
        ∂μ.restrict (cell i)) =
        (2 : ℝ≥0∞) * (∑' i, ∫⁻ x, majorant i x
          ∂μ.restrict (cell i)) := by
    calc
      (∑' i, ∫⁻ x, (2 : ℝ≥0∞) * majorant i x
          ∂μ.restrict (cell i)) =
          ∑' i, (2 : ℝ≥0∞) *
            (∫⁻ x, majorant i x ∂μ.restrict (cell i)) := by
              apply tsum_congr
              intro i
              exact lintegral_const_mul' (μ := μ.restrict (cell i)) _ _ (by norm_num)
      _ = (2 : ℝ≥0∞) * (∑' i, ∫⁻ x, majorant i x
          ∂μ.restrict (cell i)) := ENNReal.tsum_mul_left
  rw [heq]
  exact ENNReal.mul_ne_top (by norm_num) hfinite

/-- A single finite physical budget yields one finite head controlling the
sum of two noise-dependent subcell families.  This is the exact shared-head
bookkeeping adapter; all physical domination hypotheses remain explicit. -/
theorem exists_finset_uniform_shared_majorant_tail_lt_of_single_budget
    {cell : ι → Set X} {E : A → ι → Set X}
    {majorant : ι → X → ℝ≥0∞} {f₁ f₂ : A → ι → X → ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, majorant i x
      ∂μ.restrict (cell i)) ≠ ∞)
    (hE : ∀ a i, E a i ⊆ cell i)
    (hmeas₁ : ∀ a i, AEMeasurable (f₁ a i) (μ.restrict (E a i)))
    (hmeas₂ : ∀ a i, AEMeasurable (f₂ a i) (μ.restrict (E a i)))
    (hdom₁ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f₁ a i x ≤ majorant i x)
    (hdom₂ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f₂ a i x ≤ majorant i x)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ a,
      (∑' i : {i // i ∉ head}, (fun i =>
        (∫⁻ x, f₁ a i x ∂μ.restrict (E a i)) +
          (∫⁻ x, f₂ a i x ∂μ.restrict (E a i))) i) < δ := by
  exact exists_finset_uniform_shared_majorant_tail_lt
    (two_mul_majorant_budget_ne_top hfinite) hE hmeas₁ hmeas₂ hdom₁ hdom₂ hδ

end
end VPSP.N2SharedPhysicalMajorantBudget20260926

#print axioms VPSP.N2SharedPhysicalMajorantBudget20260926.two_mul_majorant_budget_ne_top
#print axioms VPSP.N2SharedPhysicalMajorantBudget20260926.exists_finset_uniform_shared_majorant_tail_lt_of_single_budget

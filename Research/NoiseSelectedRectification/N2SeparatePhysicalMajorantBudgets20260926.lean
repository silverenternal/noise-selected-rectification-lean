import Research.NoiseSelectedRectification.N2SharedPhysicalMajorantBudget20260926

/-!
# Separate-budget aggregation for the N2 shared-head route

The scalar evidence and bounded-observable numerator can arrive with two
different physical envelopes.  This file adds the elementary bridge that
forms their sum and extracts one common finite head.  It does not identify
physical cells or prove either envelope from intrinsic geometry.
-/

namespace VPSP.N2SeparatePhysicalMajorantBudgets20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.N2SharedPhysicalMajorantBudget20260926

noncomputable section

variable {X ι A : Type*} [MeasurableSpace X] [Countable ι]
variable {μ : Measure X}

/-- Two separately finite cell envelopes still provide one shared finite head.
The first family is dominated by `majorant₁`, the second by `majorant₂`; the
sum envelope is finite because each constituent budget is finite. -/
theorem exists_finset_uniform_separate_majorant_tail_lt
    {cell : ι → Set X} {E : A → ι → Set X}
    {majorant₁ majorant₂ : ι → X → ℝ≥0∞}
    {f₁ f₂ : A → ι → X → ℝ≥0∞}
    (hfinite₁ : (∑' i, ∫⁻ x, majorant₁ i x
      ∂μ.restrict (cell i)) ≠ ∞)
    (hfinite₂ : (∑' i, ∫⁻ x, majorant₂ i x
      ∂μ.restrict (cell i)) ≠ ∞)
    (hmeas₁ : ∀ i, AEMeasurable (majorant₁ i) (μ.restrict (cell i)))
    (hE : ∀ a i, E a i ⊆ cell i)
    (hfmeas₁ : ∀ a i, AEMeasurable (f₁ a i) (μ.restrict (E a i)))
    (hfmeas₂ : ∀ a i, AEMeasurable (f₂ a i) (μ.restrict (E a i)))
    (hdom₁ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f₁ a i x ≤ majorant₁ i x)
    (hdom₂ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f₂ a i x ≤ majorant₂ i x)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ a,
      (∑' i : {i // i ∉ head}, (fun i =>
        (∫⁻ x, f₁ a i x ∂μ.restrict (E a i)) +
          (∫⁻ x, f₂ a i x ∂μ.restrict (E a i))) i) < δ := by
  let combined : ι → X → ℝ≥0∞ := fun i x => majorant₁ i x + majorant₂ i x
  have hcombined : (∑' i, ∫⁻ x, combined i x
      ∂μ.restrict (cell i)) ≠ ∞ := by
    have hi : ∀ i, (∫⁻ x, combined i x ∂μ.restrict (cell i)) =
        (∫⁻ x, majorant₁ i x ∂μ.restrict (cell i)) +
          (∫⁻ x, majorant₂ i x ∂μ.restrict (cell i)) := by
      intro i
      exact lintegral_add_left' (hmeas₁ i) _
    rw [show (∑' i, ∫⁻ x, combined i x ∂μ.restrict (cell i)) =
      (∑' i, ∫⁻ x, majorant₁ i x ∂μ.restrict (cell i)) +
        (∑' i, ∫⁻ x, majorant₂ i x ∂μ.restrict (cell i)) by
      rw [show (∑' i, ∫⁻ x, combined i x ∂μ.restrict (cell i)) =
        ∑' i, ((∫⁻ x, majorant₁ i x ∂μ.restrict (cell i)) +
          (∫⁻ x, majorant₂ i x ∂μ.restrict (cell i))) by
            apply tsum_congr
            intro i
            exact hi i]
      exact ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hfinite₁, hfinite₂⟩
  apply exists_finset_uniform_shared_majorant_tail_lt_of_single_budget
    (majorant := combined) hcombined hE hfmeas₁ hfmeas₂
  · intro a i
    filter_upwards [hdom₁ a i] with x hx
    exact hx.trans (le_add_of_nonneg_right (a := majorant₁ i x)
      (b := majorant₂ i x) (by positivity))
  · intro a i
    filter_upwards [hdom₂ a i] with x hx
    calc
      f₂ a i x ≤ majorant₂ i x := hx
      _ ≤ majorant₂ i x + majorant₁ i x :=
        le_add_of_nonneg_right (a := majorant₂ i x)
          (b := majorant₁ i x) (by positivity)
      _ = majorant₁ i x + majorant₂ i x := add_comm _ _
  · exact hδ

end
end VPSP.N2SeparatePhysicalMajorantBudgets20260926

#print axioms VPSP.N2SeparatePhysicalMajorantBudgets20260926.exists_finset_uniform_separate_majorant_tail_lt

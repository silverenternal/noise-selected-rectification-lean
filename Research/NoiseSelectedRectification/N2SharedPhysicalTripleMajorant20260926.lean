import Research.NoiseSelectedRectification.N2SharedPhysicalMajorantBudget20260926

/-!
# Three-family shared physical-majorant tail middleware

The posterior bookkeeping can involve the scalar evidence, a bounded-Lipschitz
numerator, and a third cemetery/error observable.  This file records the
finite-head consequence for all three at once.  It is obtained by grouping the
first two families and applying the existing two-family theorem; the only
analytic input is one common finite envelope.  No chart, Hausdorff, coarea, or
epsilon-dependent transport assertion is made here.
-/

namespace VPSP.N2SharedPhysicalTripleMajorant20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.N2SharedPhysicalMajorantBudget20260926

noncomputable section

variable {X ι A : Type*} [MeasurableSpace X] [Countable ι]
variable {μ : Measure X}

/-- One finite envelope gives a single parameter-uniform finite head for three
noise-dependent restricted families.  The third family is useful for a
cemetery or controlled-remainder observable; all three are charged to the
same cellwise envelope. -/
theorem exists_finset_uniform_triple_majorant_tail_lt_of_single_budget
    {cell : ι → Set X} {E : A → ι → Set X}
    {majorant : ι → X → ℝ≥0∞}
    {f₁ f₂ f₃ : A → ι → X → ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, majorant i x
      ∂μ.restrict (cell i)) ≠ ∞)
    (hE : ∀ a i, E a i ⊆ cell i)
    (hmeas₁ : ∀ a i, AEMeasurable (f₁ a i) (μ.restrict (E a i)))
    (hmeas₂ : ∀ a i, AEMeasurable (f₂ a i) (μ.restrict (E a i)))
    (hmeas₃ : ∀ a i, AEMeasurable (f₃ a i) (μ.restrict (E a i)))
    (hdom₁ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f₁ a i x ≤ majorant i x)
    (hdom₂ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f₂ a i x ≤ majorant i x)
    (hdom₃ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f₃ a i x ≤ majorant i x)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ a,
      (∑' i : {i // i ∉ head},
        (fun i =>
          (∫⁻ x, f₁ a (i : ι) x ∂μ.restrict (E a (i : ι))) +
            (∫⁻ x, f₂ a (i : ι) x ∂μ.restrict (E a (i : ι))) +
            (∫⁻ x, f₃ a (i : ι) x ∂μ.restrict (E a (i : ι)))) i) < δ := by
  let f₁₂ : A → ι → X → ℝ≥0∞ := fun a i x => f₁ a i x + f₂ a i x
  have hmeas₁₂ : ∀ a i, AEMeasurable (f₁₂ a i) (μ.restrict (E a i)) := by
    intro a i
    exact (hmeas₁ a i).add (hmeas₂ a i)
  have hdom₁₂ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i),
      f₁₂ a i x ≤ (2 : ℝ≥0∞) * majorant i x := by
    intro a i
    filter_upwards [hdom₁ a i, hdom₂ a i] with x h₁ h₂
    calc
      f₁₂ a i x = f₁ a i x + f₂ a i x := rfl
      _ ≤ majorant i x + majorant i x := add_le_add h₁ h₂
      _ = (2 : ℝ≥0∞) * majorant i x := by rw [two_mul]
  have hdom₃' : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i),
      f₃ a i x ≤ (2 : ℝ≥0∞) * majorant i x := by
    intro a i
    filter_upwards [hdom₃ a i] with x h₃
    calc
      f₃ a i x ≤ majorant i x := h₃
      _ ≤ majorant i x + majorant i x := by exact le_add_self
      _ = (2 : ℝ≥0∞) * majorant i x := by rw [two_mul]
  have hfinite₂ : (∑' i, ∫⁻ x, (2 : ℝ≥0∞) * majorant i x
      ∂μ.restrict (cell i)) ≠ ∞ :=
    two_mul_majorant_budget_ne_top hfinite
  obtain ⟨head, htail⟩ :=
    exists_finset_uniform_shared_majorant_tail_lt_of_single_budget
      (cell := cell) (E := E) (majorant := fun i x => (2 : ℝ≥0∞) * majorant i x)
      (f₁ := f₁₂) (f₂ := f₃) hfinite₂ hE hmeas₁₂ hmeas₃
      (by simpa using hdom₁₂)
      (by simpa using hdom₃') hδ
  refine ⟨head, fun a => ?_⟩
  let g₁₂ : {i // i ∉ head} → ℝ≥0∞ := fun i =>
    ∫⁻ x, f₁₂ a (i : ι) x ∂μ.restrict (E a (i : ι))
  let g₃ : {i // i ∉ head} → ℝ≥0∞ := fun i =>
    ∫⁻ x, f₃ a (i : ι) x ∂μ.restrict (E a (i : ι))
  have hsplit : ∀ i, g₁₂ i + g₃ i =
      ((∫⁻ x, f₁ a (i : ι) x ∂μ.restrict (E a (i : ι))) +
        (∫⁻ x, f₂ a (i : ι) x ∂μ.restrict (E a (i : ι)))) + g₃ i := by
    intro i
    simp only [g₁₂, g₃, f₁₂, lintegral_add_left' (hmeas₁ a (i : ι))]
  have hresult : (∑' i, (g₁₂ i + g₃ i)) < δ := htail a
  simpa [g₁₂, g₃, hsplit] using hresult

end
end VPSP.N2SharedPhysicalTripleMajorant20260926

#print axioms VPSP.N2SharedPhysicalTripleMajorant20260926.exists_finset_uniform_triple_majorant_tail_lt_of_single_budget

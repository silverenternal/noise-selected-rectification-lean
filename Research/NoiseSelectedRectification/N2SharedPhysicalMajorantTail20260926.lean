import Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Shared physical-majorant tail middleware

This is the analytic part of the common-majorant gate.  It proves that one
finite physical envelope controls two cell families at once (for example the
scalar evidence and a bounded-observable numerator).  The geometric
instantiation of the envelope is intentionally left to callers.
-/

namespace VPSP.N2SharedPhysicalMajorantTail20260926

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

variable {X ι A : Type*} [MeasurableSpace X] [Countable ι]
variable {μ : Measure X}

/-- A single finite envelope gives one noise-uniform finite head for the sum
of two normalized cell families.  Both families may use noise-dependent
subcells of the same fixed physical cells and are only required to be
almost-everywhere dominated by that envelope.

The factor `2` is bookkeeping: each summand is bounded by the same envelope.
No physical transport or Hausdorff/coarea premise is hidden here.
-/
theorem exists_finset_uniform_shared_majorant_tail_lt
    {cell : ι → Set X} {E : A → ι → Set X}
    {majorant : ι → X → ℝ≥0∞} {f₁ f₂ : A → ι → X → ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, (2 : ℝ≥0∞) * majorant i x
      ∂μ.restrict (cell i)) ≠ ∞)
    (hE : ∀ a i, E a i ⊆ cell i)
    (hmeas₁ : ∀ a i, AEMeasurable (f₁ a i) (μ.restrict (E a i)))
    (hmeas₂ : ∀ a i, AEMeasurable (f₂ a i) (μ.restrict (E a i)))
    (hdom₁ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f₁ a i x ≤ majorant i x)
    (hdom₂ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f₂ a i x ≤ majorant i x)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ a,
      (∑' i : {i // i ∉ head},
        (fun i =>
          (∫⁻ x, f₁ a i x ∂μ.restrict (E a i)) +
            (∫⁻ x, f₂ a i x ∂μ.restrict (E a i))) i) < δ := by
  let f : A → ι → X → ℝ≥0∞ := fun a i x => f₁ a i x + f₂ a i x
  have hdom : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f a i x ≤ (2 : ℝ≥0∞) * majorant i x := by
    intro a i
    filter_upwards [hdom₁ a i, hdom₂ a i] with x h₁ h₂
    calc
      f a i x = f₁ a i x + f₂ a i x := rfl
      _ ≤ majorant i x + majorant i x := add_le_add h₁ h₂
      _ = (2 : ℝ≥0∞) * majorant i x := by rw [two_mul]
  obtain ⟨head, htail⟩ :=
    P2NSRSPhysicalMajorant.exists_finset_uniform_restricted_tail_lt
      (cell := cell) (E := E) (majorant := fun i x => (2 : ℝ≥0∞) * majorant i x)
      (f := f) hfinite hE hdom hδ
  refine ⟨head, fun a => ?_⟩
  let g₁ : {i // i ∉ head} → ℝ≥0∞ := fun i =>
    ∫⁻ x, f₁ a (i : ι) x ∂μ.restrict (E a (i : ι))
  let g₂ : {i // i ∉ head} → ℝ≥0∞ := fun i =>
    ∫⁻ x, f₂ a (i : ι) x ∂μ.restrict (E a (i : ι))
  let g : {i // i ∉ head} → ℝ≥0∞ := fun i =>
    ∫⁻ x, f a (i : ι) x ∂μ.restrict (E a (i : ι))
  have hi : ∀ i, g₁ i + g₂ i = g i := by
    intro i
    simp only [g₁, g₂, g, f, lintegral_add_left' (hmeas₁ a (i : ι))]
  have hresult : (∑' i, (g₁ i + g₂ i)) < δ := by
    calc
      (∑' i, (g₁ i + g₂ i)) = ∑' i, (g i) := tsum_congr hi
      _ < δ := htail a
  simpa [g₁, g₂] using hresult


end
end VPSP.N2SharedPhysicalMajorantTail20260926

#print axioms VPSP.N2SharedPhysicalMajorantTail20260926.exists_finset_uniform_shared_majorant_tail_lt

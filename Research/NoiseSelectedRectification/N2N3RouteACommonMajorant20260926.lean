import Research.NoiseSelectedRectification.N2PhysicalImageIntegralDomination20260926
import Research.NoiseSelectedRectification.N2SharedPhysicalTripleMajorant20260926

/-!
# Route-A common-majorant allocation certificate

This theorem is the shortest certified transport allocation bridge.  A common
finite source majorant, measurable embeddings, and an explicit domination
`ν ≤ C • map f μ` produce one parameter-uniform finite head for three target
physical families.  The physical target integrals are first pulled back by the
image-domination certificate and then charged to `C * majorant`.

No Hausdorff/coarea identification or generic NSR transport is inferred.
-/
namespace VPSP.N2N3RouteACommonMajorant20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.N2PhysicalImageIntegralDomination20260926
open VPSP.N2SharedPhysicalTripleMajorant20260926

noncomputable section

variable {α β ι A : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [Countable ι]
variable {μ : Measure α}

/-- A single source budget and one explicit image-measure certificate give a
uniform finite head for three physical target families.  The target family is
indexed by the parameter `a` and cell `i`; every target integral is taken on
`ν a i` restricted to the embedded image of `E a i`.
-/
theorem exists_finset_uniform_physical_triple_tail_lt_of_common_majorant
    {f : ι → α → β} (hf : ∀ i, MeasurableEmbedding (f i))
    {cell : ι → Set α} {E : A → ι → Set α}
    {ν : A → ι → Measure β} {C : ℝ≥0∞}
    {majorant : ι → α → ℝ≥0∞}
    {q₁ q₂ q₃ : A → ι → β → ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cell i)) ≠ ∞)
    (hC : C ≠ ∞)
    (hE : ∀ a i, E a i ⊆ cell i)
    (hν : ∀ a i, ν a i ≤ C • Measure.map (f i) μ)
    (hs : ∀ a i, MeasurableSet (E a i))
    (hq₁ : ∀ a i, Measurable (q₁ a i))
    (hq₂ : ∀ a i, Measurable (q₂ a i))
    (hq₃ : ∀ a i, Measurable (q₃ a i))
    (hdom₁ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), q₁ a i (f i x) ≤ majorant i x)
    (hdom₂ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), q₂ a i (f i x) ≤ majorant i x)
    (hdom₃ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), q₃ a i (f i x) ≤ majorant i x)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ a,
      (∑' i : {i // i ∉ head}, (fun i =>
        (∫⁻ y, q₁ a (i : ι) y ∂(ν a (i : ι)).restrict (f (i : ι) '' E a (i : ι))) +
          (∫⁻ y, q₂ a (i : ι) y ∂(ν a (i : ι)).restrict (f (i : ι) '' E a (i : ι))) +
          (∫⁻ y, q₃ a (i : ι) y ∂(ν a (i : ι)).restrict (f (i : ι) '' E a (i : ι)))) i) < δ := by
  let M : ι → α → ℝ≥0∞ := fun i x => C * majorant i x
  have hMfinite : (∑' i, ∫⁻ x, M i x ∂μ.restrict (cell i)) ≠ ∞ := by
    have heq : (∑' i, ∫⁻ x, M i x ∂μ.restrict (cell i)) =
        C * (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cell i)) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro i
      exact (lintegral_const_mul' (μ := μ.restrict (cell i)) C (majorant i) hC)
    rw [heq]
    exact ENNReal.mul_ne_top hC hfinite
  let p₁ : A → ι → α → ℝ≥0∞ := fun a i x => C * q₁ a i (f i x)
  let p₂ : A → ι → α → ℝ≥0∞ := fun a i x => C * q₂ a i (f i x)
  let p₃ : A → ι → α → ℝ≥0∞ := fun a i x => C * q₃ a i (f i x)
  have hp₁ : ∀ a i, AEMeasurable (p₁ a i) (μ.restrict (E a i)) := by
    intro a i
    simpa [p₁, mul_comm] using (((hq₁ a i).comp (hf i).measurable).aemeasurable.mul_const C)
  have hp₂ : ∀ a i, AEMeasurable (p₂ a i) (μ.restrict (E a i)) := by
    intro a i
    simpa [p₂, mul_comm] using (((hq₂ a i).comp (hf i).measurable).aemeasurable.mul_const C)
  have hp₃ : ∀ a i, AEMeasurable (p₃ a i) (μ.restrict (E a i)) := by
    intro a i
    simpa [p₃, mul_comm] using (((hq₃ a i).comp (hf i).measurable).aemeasurable.mul_const C)
  have hpd₁ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), p₁ a i x ≤ M i x := by
    intro a i
    filter_upwards [hdom₁ a i] with x hx
    exact mul_le_mul_left' hx C
  have hpd₂ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), p₂ a i x ≤ M i x := by
    intro a i
    filter_upwards [hdom₂ a i] with x hx
    exact mul_le_mul_left' hx C
  have hpd₃ : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), p₃ a i x ≤ M i x := by
    intro a i
    filter_upwards [hdom₃ a i] with x hx
    exact mul_le_mul_left' hx C
  obtain ⟨head, htail⟩ :=
    exists_finset_uniform_triple_majorant_tail_lt_of_single_budget
      (cell := cell) (E := E) (majorant := M)
      (f₁ := p₁) (f₂ := p₂) (f₃ := p₃)
      hMfinite hE hp₁ hp₂ hp₃ hpd₁ hpd₂ hpd₃ hδ
  refine ⟨head, fun a => ?_⟩
  refine lt_of_le_of_lt ?_ (htail a)
  apply ENNReal.tsum_le_tsum
  intro i
  have h1 := lintegral_image_le_const_mul_pullback (f (i : ι)) (hf (i : ι)) μ (ν a (i : ι)) C
      (hν a (i : ι)) (hs a (i : ι)) (hq₁ a (i : ι))
  have h2 := lintegral_image_le_const_mul_pullback (f (i : ι)) (hf (i : ι)) μ (ν a (i : ι)) C
      (hν a (i : ι)) (hs a (i : ι)) (hq₂ a (i : ι))
  have h3 := lintegral_image_le_const_mul_pullback (f (i : ι)) (hf (i : ι)) μ (ν a (i : ι)) C
      (hν a (i : ι)) (hs a (i : ι)) (hq₃ a (i : ι))
  have e1 : (∫⁻ x, p₁ a (i : ι) x ∂μ.restrict (E a (i : ι))) =
      C * (∫⁻ x, q₁ a (i : ι) (f (i : ι) x) ∂μ.restrict (E a (i : ι))) := by
    simp only [p₁]
    rw [lintegral_const_mul' _ _ hC]
  have e2 : (∫⁻ x, p₂ a (i : ι) x ∂μ.restrict (E a (i : ι))) =
      C * (∫⁻ x, q₂ a (i : ι) (f (i : ι) x) ∂μ.restrict (E a (i : ι))) := by
    simp only [p₂]
    rw [lintegral_const_mul' _ _ hC]
  have e3 : (∫⁻ x, p₃ a (i : ι) x ∂μ.restrict (E a (i : ι))) =
      C * (∫⁻ x, q₃ a (i : ι) (f (i : ι) x) ∂μ.restrict (E a (i : ι))) := by
    simp only [p₃]
    rw [lintegral_const_mul' _ _ hC]
  have h1' : (∫⁻ y, q₁ a (i : ι) y ∂(ν a (i : ι)).restrict (f (i : ι) '' E a (i : ι))) ≤
      ∫⁻ x, p₁ a (i : ι) x ∂μ.restrict (E a (i : ι)) := by
    rw [e1]
    exact h1
  have h2' : (∫⁻ y, q₂ a (i : ι) y ∂(ν a (i : ι)).restrict (f (i : ι) '' E a (i : ι))) ≤
      ∫⁻ x, p₂ a (i : ι) x ∂μ.restrict (E a (i : ι)) := by
    rw [e2]
    exact h2
  have h3' : (∫⁻ y, q₃ a (i : ι) y ∂(ν a (i : ι)).restrict (f (i : ι) '' E a (i : ι))) ≤
      ∫⁻ x, p₃ a (i : ι) x ∂μ.restrict (E a (i : ι)) := by
    rw [e3]
    exact h3
  exact add_le_add (add_le_add h1' h2') h3' 

end
end VPSP.N2N3RouteACommonMajorant20260926

#print axioms VPSP.N2N3RouteACommonMajorant20260926.exists_finset_uniform_physical_triple_tail_lt_of_common_majorant

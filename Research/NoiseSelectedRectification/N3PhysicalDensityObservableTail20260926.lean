import Research.NoiseSelectedRectification.N2PhysicalDensityVariableTailConsumer20260926

/-!
# Observable tails from parameter-dependent bounded physical densities

This consumer turns a physical mass-tail certificate into a bounded
nonnegative observable-tail certificate.  It is intentionally conditional on
the same density, measurability, and source-majorant data.
-/
namespace VPSP.N3PhysicalDensityObservableTail20260926

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

variable {X ι A : Type*} [MeasurableSpace X]
variable {μ : Measure X}

theorem exists_finset_uniform_variable_density_observable_tail_lt
    {cell : ι → Set X} {E : A → ι → Set X}
    {w : A → X → ℝ≥0∞} {g φ : A → ι → X → ℝ≥0∞}
    {M : ι → X → ℝ≥0∞} {B C : ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, M i x ∂μ.restrict (cell i)) ≠ ∞)
    (hE : ∀ a i, E a i ⊆ cell i)
    (hw : ∀ a i, AEMeasurable (w a) (μ.restrict (E a i)))
    (hg : ∀ a i, AEMeasurable (g a i) (μ.restrict (E a i)))
    (hφ : ∀ a i, AEMeasurable (φ a i) (μ.restrict (E a i)))
    (hB : B ≠ ∞) (hC : C ≠ ∞)
    (hwd : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), w a x ≤ C)
    (hφB : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), φ a i x ≤ B)
    (hgm : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), g a i x ≤ M i x)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ a,
      (∑' i : {i // i ∉ head},
        ∫⁻ x, φ a i x * g a i x ∂((μ.restrict (E a i)).withDensity (w a))) < δ := by
  let pM : ι → X → ℝ≥0∞ := fun i x => B * M i x
  have hfiniteB : (∑' i, ∫⁻ x, B * M i x ∂μ.restrict (cell i)) ≠ ∞ := by
    rw [show (∑' i, ∫⁻ x, B * M i x ∂μ.restrict (cell i)) =
      B * (∑' i, ∫⁻ x, M i x ∂μ.restrict (cell i)) by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro i
        exact (lintegral_const_mul' (μ := μ.restrict (cell i)) B (M i) hB)]
    exact ENNReal.mul_ne_top hB hfinite
  have hprod : ∀ a i, AEMeasurable (fun x => φ a i x * g a i x)
      (μ.restrict (E a i)) := by
    intro a i
    exact (hφ a i).mul (hg a i)
  have hprod_dom : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i),
      φ a i x * g a i x ≤ B * M i x := by
    intro a i
    filter_upwards [hφB a i, hgm a i] with x hφx hgx
    exact mul_le_mul hφx hgx (by positivity) (by positivity)
  obtain ⟨head, htail⟩ :=
    VPSP.N2PhysicalDensityVariableTailConsumer20260926.exists_finset_uniform_variable_density_tail_lt
      (cell := cell) (E := E) (w := w)
      (g := fun a i x => φ a i x * g a i x) (M := pM)
      hfiniteB hE hw hprod hC hwd hprod_dom hδ
  exact ⟨head, htail⟩

end
end VPSP.N3PhysicalDensityObservableTail20260926

#print axioms VPSP.N3PhysicalDensityObservableTail20260926.exists_finset_uniform_variable_density_observable_tail_lt

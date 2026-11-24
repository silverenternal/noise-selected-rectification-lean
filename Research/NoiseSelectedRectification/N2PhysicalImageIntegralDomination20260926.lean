import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Research.NoiseSelectedRectification.N2MeasurableEmbeddingImageMeasure20260926

/-!
# N2 image-side integral domination under a measurable embedding

A measurable embedding identifies the map pushforward of a source cell with
its literal target image.  This file adds the quantitative certificate needed
by the physical-tail route: if a target/physical measure is bounded by a
constant multiple of that pushforward, every nonnegative target integral on
the image is bounded by the same constant times the pulled-back source
integral.  The measure domination is retained as an explicit caller premise;
this does not identify Hausdorff or coarea measure automatically.
-/
namespace VPSP.N2PhysicalImageIntegralDomination20260926

open Set MeasureTheory

/-- Quantitative image transport for one measurable source cell.  The target
measure may be any measure dominated by `C • map f μ`; no Hausdorff/coarea
identification is inferred. -/
theorem lintegral_image_le_const_mul_pullback
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : MeasurableEmbedding f)
    (μ : Measure α) (ν : Measure β) (C : ENNReal)
    (hν : ν ≤ C • Measure.map f μ)
    {s : Set α} (hs : MeasurableSet s)
    {g : β → ENNReal} (hg : Measurable g) :
    (∫⁻ y, g y ∂(ν.restrict (f '' s))) ≤
      C * (∫⁻ x, g (f x) ∂(μ.restrict s)) := by
  have himage : MeasurableSet (f '' s) := hf.measurableSet_image.2 hs
  have hres : ν.restrict (f '' s) ≤
      (C • Measure.map f μ).restrict (f '' s) :=
    Measure.restrict_mono (Set.Subset.rfl) hν
  rw [Measure.restrict_smul] at hres
  rw [Measure.restrict_map hf.measurable himage] at hres
  rw [Set.preimage_image_eq s hf.injective] at hres
  have hleft :
      (∫⁻ y, g y ∂(ν.restrict (f '' s))) ≤
        ∫⁻ y, g y ∂(C • Measure.map f (μ.restrict s)) := by
    exact MeasureTheory.lintegral_mono' hres (le_refl g)
  calc
    (∫⁻ y, g y ∂(ν.restrict (f '' s))) ≤
        ∫⁻ y, g y ∂(C • Measure.map f (μ.restrict s)) := hleft
    _ = C * (∫⁻ x, g (f x) ∂(μ.restrict s)) := by
      rw [MeasureTheory.lintegral_smul_measure]
      rw [MeasureTheory.lintegral_map hg hf.measurable]
      simp [smul_eq_mul]

end VPSP.N2PhysicalImageIntegralDomination20260926

#print axioms VPSP.N2PhysicalImageIntegralDomination20260926.lintegral_image_le_const_mul_pullback

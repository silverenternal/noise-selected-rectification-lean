import Mathlib.MeasureTheory.Measure.Map

/-!
# N2 measurable-embedding image measure certificate

This file supplies the smallest generic producer needed before any physical
Hausdorff/coarea theorem: a measurable embedding transports the source measure
of every measurable source cell exactly to the measure of its image.  It is a
measure-map identity only; it does not identify the physical measure with a
Hausdorff measure or assert a nonlinear area formula.
-/
namespace VPSP.N2MeasurableEmbeddingImageMeasure20260926

open Set MeasureTheory

/-- Exact image-measure transport for a measurable embedding. -/
theorem map_image_eq_measure_of_measurableEmbedding
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : MeasurableEmbedding f) (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) :
    Measure.map f μ (f '' s) = μ s := by
  rw [Measure.map_apply hf.measurable (hf.measurableSet_image.2 hs)]
  rw [hf.injective.preimage_image]

/-- In particular, a measurable source-null cell has a null image under a
    measurable embedding.  This is the generic null-transport certificate;
    its physical use still requires a proof that the target measure is this
    map (or an absolutely continuous measure with respect to it). -/
theorem map_image_eq_zero_of_measurableEmbedding
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : MeasurableEmbedding f) (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (hzero : μ s = 0) :
    Measure.map f μ (f '' s) = 0 := by
  rw [map_image_eq_measure_of_measurableEmbedding f hf μ hs, hzero]

end VPSP.N2MeasurableEmbeddingImageMeasure20260926

#print axioms VPSP.N2MeasurableEmbeddingImageMeasure20260926.map_image_eq_measure_of_measurableEmbedding
#print axioms VPSP.N2MeasurableEmbeddingImageMeasure20260926.map_image_eq_zero_of_measurableEmbedding

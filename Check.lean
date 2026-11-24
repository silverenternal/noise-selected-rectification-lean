import Research.NoiseSelectedRectification.N2MeasurableEmbeddingImageMeasure20260926
open Set MeasureTheory
example {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
 (f : α → β) (μ : Measure α) (ν : Measure β)
 (h : ν ≪ (Measure.map f μ)) : True := by trivial

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Research.NoiseSelectedRectification.N2MeasurableEmbeddingImageMeasure20260926

/-!
# N2 physical image-null consumer under an explicit map-side certificate

A measurable embedding transports source-cell mass exactly for the map measure.
This module records the precise additional hypothesis under which that map-side
identity becomes a target/physical nullity statement: the candidate physical
measure must be absolutely continuous with respect to the embedding pushforward.
The statement is deliberately map-side and does not identify a Hausdorff or
coarea measure.
-/
namespace VPSP.N2PhysicalImageNullFromEmbeddingAC20260926

open Set MeasureTheory

/-- A source-null measurable cell has null mass for any target measure that is
absolutely continuous with respect to the measurable-embedding pushforward.
This is the minimal restricted physical certificate consumed by an N2 caller.
-/
theorem physical_image_null_of_embedding_absolutelyContinuous
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : MeasurableEmbedding f)
    (μ : Measure α) (ν : Measure β)
    (hνmap : ν ≪ (Measure.map f μ))
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s = 0) :
    ν (f '' s) = 0 := by
  apply hνmap
  exact VPSP.N2MeasurableEmbeddingImageMeasure20260926.map_image_eq_zero_of_measurableEmbedding
    f hf μ hs hμs

/-- The same certificate applies after restricting the target measure to the
literal image of a measurable source cell.  This form is useful for a cellwise
physical allocation and still assumes only map-side absolute continuity.
-/
theorem restricted_physical_image_null_of_embedding_absolutelyContinuous
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : MeasurableEmbedding f)
    (μ : Measure α) (ν : Measure β)
    (hνmap : ν ≪ (Measure.map f μ))
    {cell s : Set α} (hsc : s ⊆ cell)
    (hs : MeasurableSet s) (hμs : μ s = 0) :
    (ν.restrict (f '' cell)) (f '' s) = 0 := by
  rw [Measure.restrict_apply (hf.measurableSet_image.2 hs)]
  have himage : f '' s ⊆ f '' cell := Set.image_mono hsc
  rw [inter_eq_left.mpr himage]
  exact physical_image_null_of_embedding_absolutelyContinuous f hf μ ν hνmap hs hμs

end VPSP.N2PhysicalImageNullFromEmbeddingAC20260926

#print axioms VPSP.N2PhysicalImageNullFromEmbeddingAC20260926.physical_image_null_of_embedding_absolutelyContinuous
#print axioms VPSP.N2PhysicalImageNullFromEmbeddingAC20260926.restricted_physical_image_null_of_embedding_absolutelyContinuous

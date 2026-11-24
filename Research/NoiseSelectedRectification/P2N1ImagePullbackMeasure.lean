import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace VPSP.P2N1ImagePullbackMeasure
open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- Pull back a target Hausdorff measure along a measurable embedding. -/
def imagePullbackMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (μ : Measure Y) : Measure X := Measure.comap f μ

/-- On every measurable source cell, the pullback measure is exactly the target
Hausdorff measure of its literal image.  This is a measure construction fact,
not an area formula. -/
theorem imagePullbackMeasure_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : MeasurableEmbedding f) (μ : Measure Y)
    {C : Set X} (hC : MeasurableSet C) :
    imagePullbackMeasure f μ C = μ (f '' C) := by
  exact Measure.comap_apply f hf.injective hf.measurableSet_image' μ hC

/-- A continuous injection on a Borel measurable Polish domain gives the
measurable embedding needed by the pullback construction.  The source is the
subtype `s`; hence every measurable subtype cell has an image-measure eval. -/
theorem continuousOn_restrict_imagePullback_apply
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} {s : Set X} (hs : MeasurableSet s)
    (hfc : ContinuousOn f s) (hfi : Set.InjOn f s) (μ : Measure Y)
    {C : Set s} (hC : MeasurableSet C) :
    imagePullbackMeasure (s.restrict f) μ C = μ (f '' ((↑) '' C)) := by
  have he : MeasurableEmbedding (s.restrict f) :=
    hfc.measurableEmbedding hs hfi
  have h := imagePullbackMeasure_apply he μ hC
  rw [show s.restrict f '' C = f '' ((↑) '' C) by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x : X), ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩] at h
  exact h

/-- Push the subtype pullback back to the ambient source.  On a measurable
ambient cell contained in `s`, evaluation is exactly the Hausdorff measure of
its literal image. -/
def ambientImageMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (s : Set X) (μ : Measure Y) : Measure X :=
  Measure.map ((↑) : s → X) (imagePullbackMeasure (s.restrict f) μ)

theorem ambientImageMeasure_apply
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} {s : Set X} (hs : MeasurableSet s)
    (hfc : ContinuousOn f s) (hfi : Set.InjOn f s) (μ : Measure Y)
    {B : Set X} (hB : MeasurableSet B) (hBs : B ⊆ s) :
    ambientImageMeasure f s μ B = μ (f '' B) := by
  have he : MeasurableEmbedding (s.restrict f) := hfc.measurableEmbedding hs hfi
  rw [ambientImageMeasure, Measure.map_apply (MeasurableEmbedding.subtype_coe hs).measurable
    hB]
  change Measure.comap (s.restrict f) μ (Subtype.val ⁻¹' B) = _
  rw [Measure.comap_apply (s.restrict f) he.injective he.measurableSet_image' μ
    (hB.preimage (MeasurableEmbedding.subtype_coe hs).measurable)]
  congr 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(z : X), hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hBs hx⟩, hx, rfl⟩

end
end VPSP.P2N1ImagePullbackMeasure

#print axioms VPSP.P2N1ImagePullbackMeasure.imagePullbackMeasure_apply
#print axioms VPSP.P2N1ImagePullbackMeasure.continuousOn_restrict_imagePullback_apply
#print axioms VPSP.P2N1ImagePullbackMeasure.ambientImageMeasure_apply

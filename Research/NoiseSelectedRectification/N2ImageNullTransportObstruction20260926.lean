import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Map

/-!
# N2 image-null transport obstruction

A source-null set need not have a source-null preimage under its image.  Without
an injectivity/fibre-separation hypothesis, pushing a source measure through a
map can charge the image of a source-null set.  Thus a generic physical image
transport statement needs more than a map and a source integral estimate.
-/
namespace VPSP.N2ImageNullTransportObstruction20260926

open Set MeasureTheory

/-- A constant map collapses a positive source atom onto the image of a
    source-null singleton.  Hence source nullity does not imply pushed-forward
    physical nullity for arbitrary maps. -/
theorem source_null_image_not_map_null :
    ∃ (μ : Measure ℝ) (f : ℝ → ℝ) (s : Set ℝ),
      Measurable f ∧ μ s = 0 ∧ Measure.map f μ (f '' s) ≠ 0 := by
  let μ : Measure ℝ := Measure.dirac (1 : ℝ)
  let f : ℝ → ℝ := fun _ => 0
  let s : Set ℝ := ({0} : Set ℝ)
  refine ⟨μ, f, s, measurable_const, ?_, ?_⟩
  · simp [μ, s]
  · simp [μ, f, s]

end VPSP.N2ImageNullTransportObstruction20260926

#print axioms VPSP.N2ImageNullTransportObstruction20260926.source_null_image_not_map_null

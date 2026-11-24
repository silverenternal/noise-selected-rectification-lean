import Mathlib.MeasureTheory.Integral.Prod
namespace VPSP.P2ProductRectangleLintegral
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem lintegral_prod_rectangle_mul
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict s))
    (hg : AEMeasurable g (ν.restrict t)) :
    ∫⁻ z in s ×ˢ t, f z.1 * g z.2 ∂(μ.prod ν) =
      (∫⁻ x in s, f x ∂μ) * (∫⁻ y in t, g y ∂ν) := by
  rw [← Measure.prod_restrict]
  rw [lintegral_prod_mul hf hg]

end
end VPSP.P2ProductRectangleLintegral
#print axioms VPSP.P2ProductRectangleLintegral.lintegral_prod_rectangle_mul

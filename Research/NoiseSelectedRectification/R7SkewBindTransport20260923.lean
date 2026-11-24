import Research.NoiseSelectedRectification.R7ScalarPhysicalPosteriorObjects20260923

/-! Generic finite skew-product transport into a conditional `Measure.bind`. -/
namespace VPSP.R7SkewBindTransport20260923
open MeasureTheory Set
noncomputable section
 theorem map_skew_eq_bind {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (g : α → β → γ) (K : α → Measure γ)
    (hg : Measurable (Function.uncurry g))
    (hK : ∀ x, Measure.map (g x) ν = K x)
    (hKmeas : AEMeasurable (fun x => Measure.map (Prod.mk x) (K x)) μ) :
    Measure.map (fun p : α × β => (p.1, g p.1 p.2)) (μ.prod ν) =
      μ.bind (fun x => Measure.map (Prod.mk x) (K x)) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (by
    exact measurable_fst.prodMk hg) hs]
  rw [Measure.prod_apply (by
    exact (measurable_fst.prodMk hg) hs), Measure.bind_apply hs hKmeas]
  apply lintegral_congr
  intro x
  rw [← hK x, Measure.map_map measurable_prodMk_left (hg.of_uncurry_left)]
  rw [Measure.map_apply (by
    exact measurable_prodMk_left.comp (hg.of_uncurry_left)) hs]
  rfl
end
end VPSP.R7SkewBindTransport20260923

#print axioms VPSP.R7SkewBindTransport20260923.map_skew_eq_bind

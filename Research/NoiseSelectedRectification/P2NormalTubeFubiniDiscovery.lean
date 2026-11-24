import Research.NoiseSelectedRectification.P1FiniteNormalTube
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate
namespace VPSP.P2NormalTubeFubiniDiscovery
open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Tonelli for a measurable coordinate subcell, expressed through its actual
normal sections.  This removes the product-measure bookkeeping from a future
G1-2/G2-2 section estimate.  It does not assert any bound on those sections. -/
theorem lintegralOn_productSubcell_eq_iterated_normalSections
    {A T : Type*} [MeasurableSpace A] [MeasurableSpace T]
    {mu : Measure A} {nu : Measure T} [SFinite mu] [SFinite nu]
    (B : Set (A × T)) (hB : MeasurableSet B)
    (W : A × T → ℝ≥0∞) (hW : Measurable W) :
    ∫⁻ p in B, W p ∂(mu.prod nu) =
      ∫⁻ a, ∫⁻ t in {t | (a, t) ∈ B}, W (a, t) ∂nu ∂mu := by
  rw [← lintegral_indicator hB]
  rw [MeasureTheory.lintegral_prod _ (hW.indicator hB).aemeasurable]
  apply lintegral_congr
  intro a
  have hsection : MeasurableSet {t : T | (a, t) ∈ B} := by
    exact hB.preimage (measurable_const.prodMk measurable_id)
  calc
    ∫⁻ t, B.indicator W (a, t) ∂nu =
        ∫⁻ t, ({t | (a, t) ∈ B}).indicator (fun t => W (a, t)) t ∂nu := by
      apply lintegral_congr
      intro t
      by_cases h : (a, t) ∈ B <;> simp [h]
    _ = ∫⁻ t in {t | (a, t) ∈ B}, W (a, t) ∂nu :=
      lintegral_indicator hsection _

end
end VPSP.P2NormalTubeFubiniDiscovery

#print axioms VPSP.P2NormalTubeFubiniDiscovery.lintegralOn_productSubcell_eq_iterated_normalSections

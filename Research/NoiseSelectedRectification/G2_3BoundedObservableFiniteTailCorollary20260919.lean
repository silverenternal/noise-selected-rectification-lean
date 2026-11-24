import Research.NoiseSelectedRectification.G2_3ConditionalBLFromTailMeasure20260919

/-!
# G2-3 finite-tail corollary for bounded observables

For a finite tail measure, the unit-BL bound itself supplies all tail-side
integrability hypotheses used by the observable domination interface.  This
small atom isolates that simplification; head/law integrability and the
measure decomposition remain caller obligations.
-/

namespace VPSP.G2_3BoundedObservableFiniteTailCorollary20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

theorem integrable_unitBL_test_of_finite_measure
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (mu : Measure X) (test : X → ℝ) (htest : IsUnitBoundedLipschitz test)
    (hfinite : mu Set.univ < ⊤) : Integrable test mu := by
  letI : IsFiniteMeasure mu := ⟨hfinite⟩
  exact Integrable.of_bound
    htest.measurable.stronglyMeasurable.aestronglyMeasurable 1
    (Filter.Eventually.of_forall htest.1)

theorem integrable_unitBL_norm_of_finite_measure
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (mu : Measure X) (test : X → ℝ) (htest : IsUnitBoundedLipschitz test)
    (hfinite : mu Set.univ < ⊤) : Integrable (fun x => ‖test x‖) mu := by
  letI : IsFiniteMeasure mu := ⟨hfinite⟩
  exact Integrable.of_bound
    htest.measurable.stronglyMeasurable.aestronglyMeasurable.norm 1
    (Filter.Eventually.of_forall (fun x => by simpa using htest.1 x))

theorem integrable_one_of_finite_measure
    {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (hfinite : mu Set.univ < ⊤) :
    Integrable (fun _ : X => (1 : ℝ)) mu := by
  letI : IsFiniteMeasure mu := ⟨hfinite⟩
  exact integrable_const 1

end
end VPSP.G2_3BoundedObservableFiniteTailCorollary20260919

#print axioms VPSP.G2_3BoundedObservableFiniteTailCorollary20260919.integrable_unitBL_test_of_finite_measure

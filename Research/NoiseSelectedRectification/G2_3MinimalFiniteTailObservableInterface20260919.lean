import Research.NoiseSelectedRectification.G2_3BoundedObservableFiniteTailCorollary20260919
import Research.NoiseSelectedRectification.G2_3ObservableMassFromTailMeasure20260919

/-!
# Minimal finite-tail observable interface for G2-3

For a fixed unit-BL test, finite tail mass removes the three tail-side
integrability premises from the general observable domination theorem.  The
remaining assumptions are exactly the eventual law/head decomposition and
head/law test integrability.
-/

namespace VPSP.G2_3MinimalFiniteTailObservableInterface20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.G2_3ObservableMassFromTailMeasure20260919
open VPSP.G2_3BoundedObservableFiniteTailCorollary20260919

noncomputable section

theorem eventually_observable_mass_bound_of_finite_tail_measure_decomposition
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law head tail : ℝ → Measure X)
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test)
    (hdecomp : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      law epsilon = head epsilon + tail epsilon)
    (hfinite : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      tail epsilon Set.univ < ⊤)
    (hlaw_integrable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Integrable test (law epsilon))
    (hhead_integrable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Integrable test (head epsilon)) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |(∫ x, test x ∂law epsilon) - (∫ x, test x ∂head epsilon)|
        ≤ (tail epsilon).real Set.univ := by
  apply eventually_observable_mass_bound_of_tailMeasure_decomposition
    law head tail test htest hdecomp hlaw_integrable hhead_integrable
  · filter_upwards [hfinite] with epsilon hε
    exact integrable_unitBL_test_of_finite_measure (tail epsilon) test htest hε
  · filter_upwards [hfinite] with epsilon hε
    exact integrable_unitBL_norm_of_finite_measure (tail epsilon) test htest hε
  · filter_upwards [hfinite] with epsilon hε
    exact integrable_one_of_finite_measure (tail epsilon) hε

end
end VPSP.G2_3MinimalFiniteTailObservableInterface20260919

#print axioms VPSP.G2_3MinimalFiniteTailObservableInterface20260919.eventually_observable_mass_bound_of_finite_tail_measure_decomposition

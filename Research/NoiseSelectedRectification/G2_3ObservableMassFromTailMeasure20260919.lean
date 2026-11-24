import Research.NoiseSelectedRectification.P2G2_3ObservableMassTailBridge20260918

/-!
# G2-3 conditional observable domination from a tail-measure decomposition

This is the minimal positive interface missing from scalar tail estimates.
When the full measure is eventually the sum of its finite head and a genuine
nonnegative tail measure, the unit-BL bound on the test gives the required
observable discrepancy bound by the tail measure's total mass.  Integrability
is kept explicit so the statement does not hide a finite-measure assumption.
-/

namespace VPSP.G2_3ObservableMassFromTailMeasure20260919

open Filter MeasureTheory Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

theorem eventually_observable_mass_bound_of_tailMeasure_decomposition
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law head tail : ℝ → Measure X)
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test)
    (hdecomp : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      law epsilon = head epsilon + tail epsilon)
    (hlaw_integrable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Integrable test (law epsilon))
    (hhead_integrable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Integrable test (head epsilon))
    (htail_integrable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Integrable test (tail epsilon))
    (htail_norm_integrable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Integrable (fun x => ‖test x‖) (tail epsilon))
    (htail_one_integrable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Integrable (fun _ : X => (1 : ℝ)) (tail epsilon)) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |(∫ x, test x ∂law epsilon) - (∫ x, test x ∂head epsilon)|
        ≤ (tail epsilon).real Set.univ := by
  filter_upwards [hdecomp, hlaw_integrable, hhead_integrable,
    htail_integrable, htail_norm_integrable, htail_one_integrable]
    with epsilon hdecompε hlawε hheadε htailε hnormε honeε
  have hadd : (∫ x, test x ∂law epsilon) =
      (∫ x, test x ∂head epsilon) + (∫ x, test x ∂tail epsilon) := by
    rw [hdecompε, MeasureTheory.integral_add_measure hheadε htailε]
  have hnorm_le : (∫ x, ‖test x‖ ∂tail epsilon) ≤
      ∫ _x : X, (1 : ℝ) ∂tail epsilon := by
    apply integral_mono_ae hnormε honeε
    exact Filter.Eventually.of_forall (fun x => htest.1 x)
  have hnorm_le_mass : (∫ x, ‖test x‖ ∂tail epsilon) ≤
      (tail epsilon).real Set.univ := by
    calc
      (∫ x, ‖test x‖ ∂tail epsilon) ≤ ∫ _x : X, (1 : ℝ) ∂tail epsilon := hnorm_le
      _ = (tail epsilon).real Set.univ := by simp [MeasureTheory.integral_const]
  calc
    |(∫ x, test x ∂law epsilon) - (∫ x, test x ∂head epsilon)| =
        |∫ x, test x ∂tail epsilon| := by rw [hadd]; ring_nf
    _ = ‖∫ x, test x ∂tail epsilon‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∫ x, ‖test x‖ ∂tail epsilon := norm_integral_le_integral_norm test
    _ ≤ (tail epsilon).real Set.univ := hnorm_le_mass

end
end VPSP.G2_3ObservableMassFromTailMeasure20260919

#print axioms VPSP.G2_3ObservableMassFromTailMeasure20260919.eventually_observable_mass_bound_of_tailMeasure_decomposition

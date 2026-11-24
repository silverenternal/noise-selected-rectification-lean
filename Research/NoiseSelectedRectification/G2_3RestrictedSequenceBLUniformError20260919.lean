import Research.NoiseSelectedRectification.G2_3RestrictedSequenceBLObservable20260919

/-!
# G2-3 restricted sequence: explicit bounded-Lipschitz error bound

For every measurable restricted head, the discrepancy of a unit bounded-
Lipschitz observable is bounded by the real mass of the complementary
restriction.  This is a pointwise estimate in the observable and index; it
does not claim a supremum/uniform BL metric, nor any NSR-S identification.
-/
namespace VPSP.G2_3RestrictedSequenceBLUniformError20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

theorem restricted_sequence_observable_error_le_complement_mass
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : Measure X) [IsFiniteMeasure law]
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test) :
    ∀ n,
      |(∫ x, test x ∂law) -
        (∫ x, test x ∂(law.restrict (A n)))|
        ≤ (law.restrict (A n)ᶜ).real Set.univ := by
  intro n
  have hhead_integrable : Integrable test (law.restrict (A n)) := by
    apply VPSP.G2_3BoundedObservableFiniteTailCorollary20260919.integrable_unitBL_test_of_finite_measure
      (mu := law.restrict (A n)) test htest
    exact measure_lt_top (law.restrict (A n)) Set.univ
  have htail_integrable : Integrable test (law.restrict (A n)ᶜ) := by
    apply VPSP.G2_3BoundedObservableFiniteTailCorollary20260919.integrable_unitBL_test_of_finite_measure
      (mu := law.restrict (A n)ᶜ) test htest
    exact measure_lt_top (law.restrict (A n)ᶜ) Set.univ
  have htail_norm_integrable :
      Integrable (fun x => ‖test x‖) (law.restrict (A n)ᶜ) := by
    apply VPSP.G2_3BoundedObservableFiniteTailCorollary20260919.integrable_unitBL_norm_of_finite_measure
      (mu := law.restrict (A n)ᶜ) test htest
    exact measure_lt_top (law.restrict (A n)ᶜ) Set.univ
  have htail_one_integrable :
      Integrable (fun _ : X => (1 : ℝ)) (law.restrict (A n)ᶜ) := by
    apply VPSP.G2_3BoundedObservableFiniteTailCorollary20260919.integrable_one_of_finite_measure
      (mu := law.restrict (A n)ᶜ)
    exact measure_lt_top (law.restrict (A n)ᶜ) Set.univ
  have hdecomp : law = law.restrict (A n) + law.restrict (A n)ᶜ := by
    simpa [add_comm] using
      (Measure.restrict_compl_add_restrict (μ := law) (s := A n) (hA n)).symm
  have hadd : (∫ x, test x ∂law) =
      (∫ x, test x ∂(law.restrict (A n))) +
        (∫ x, test x ∂(law.restrict (A n)ᶜ)) := by
    calc
      (∫ x, test x ∂law) =
          (∫ x, test x ∂(law.restrict (A n) + law.restrict (A n)ᶜ)) := by
            exact congrArg (fun μ : Measure X => ∫ x, test x ∂μ) hdecomp
      _ = (∫ x, test x ∂(law.restrict (A n))) +
          (∫ x, test x ∂(law.restrict (A n)ᶜ)) :=
        MeasureTheory.integral_add_measure hhead_integrable htail_integrable
  have hnorm_le : (∫ x, ‖test x‖ ∂(law.restrict (A n)ᶜ)) ≤
      ∫ _x : X, (1 : ℝ) ∂(law.restrict (A n)ᶜ) := by
    apply integral_mono_ae htail_norm_integrable htail_one_integrable
    exact Filter.Eventually.of_forall (fun x => htest.1 x)
  calc
    |(∫ x, test x ∂law) -
        (∫ x, test x ∂(law.restrict (A n)))| =
        |∫ x, test x ∂(law.restrict (A n)ᶜ)| := by rw [hadd]; ring_nf
    _ = ‖∫ x, test x ∂(law.restrict (A n)ᶜ)‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∫ x, ‖test x‖ ∂(law.restrict (A n)ᶜ) :=
      norm_integral_le_integral_norm test
    _ ≤ ∫ _x : X, (1 : ℝ) ∂(law.restrict (A n)ᶜ) := hnorm_le
    _ = (law.restrict (A n)ᶜ).real Set.univ := by
      simp [MeasureTheory.integral_const]

theorem parametric_restricted_observable_error_le_complement_mass
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : Measure X) [IsFiniteMeasure law]
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (index : ℝ → ℕ) (test : X → ℝ) (htest : IsUnitBoundedLipschitz test) :
    ∀ epsilon : ℝ,
      |(∫ x, test x ∂law) -
        (∫ x, test x ∂(law.restrict (A (index epsilon))))|
        ≤ (law.restrict (A (index epsilon))ᶜ).real Set.univ := by
  intro epsilon
  exact restricted_sequence_observable_error_le_complement_mass
    law A hA test htest (index epsilon)

end
end VPSP.G2_3RestrictedSequenceBLUniformError20260919

#print axioms VPSP.G2_3RestrictedSequenceBLUniformError20260919.restricted_sequence_observable_error_le_complement_mass
#print axioms VPSP.G2_3RestrictedSequenceBLUniformError20260919.parametric_restricted_observable_error_le_complement_mass

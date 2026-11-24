import Research.NoiseSelectedRectification.G2_3SequenceBLObservableReassembly20260919
import Research.NoiseSelectedRectification.G2_3BoundedObservableFiniteTailCorollary20260919
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# G2-3 restricted-set sequence BL atom

For a fixed finite law and a sequence of measurable selected regions `A n`,
this file packages the exact restriction/complement decomposition into the
sequence BL reassembly theorem.  The only asymptotic input is the real tail
mass limit; no geometric identification of `A n` is inferred.
-/

namespace VPSP.G2_3RestrictedSequenceBLObservable20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

theorem restricted_sequence_head_tail_mass_identity
    {X : Type*} [MeasurableSpace X]
    (law : Measure X) (A : ℕ → Set X)
    (hA : ∀ n, MeasurableSet (A n)) :
    ∀ n, (law.restrict (A n)ᶜ) Set.univ +
      (law.restrict (A n)) Set.univ = law Set.univ := by
  intro n
  have h := congrArg (fun μ : Measure X => μ Set.univ)
    (Measure.restrict_compl_add_restrict (μ := law) (s := A n) (hA n))
  simpa [Measure.coe_add, Pi.add_apply, add_comm] using h

theorem tendsto_restricted_sequence_observable_difference
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : Measure X) [IsFiniteMeasure law]
    (A : ℕ → Set X)
    (hA : ∀ n, MeasurableSet (A n))
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test)
    (htailMass_zero : Tendsto
      (fun n => (law.restrict (A n)ᶜ).real Set.univ)
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      (∫ x, test x ∂law) -
        (∫ x, test x ∂(law.restrict (A n)))) atTop (𝓝 0) := by
  let head : ℕ → Measure X := fun n => law.restrict (A n)
  let tail : ℕ → Measure X := fun n => law.restrict (A n)ᶜ
  have hdecomp : ∀ n, law = head n + tail n := by
    intro n
    dsimp [head, tail]
    have h := Measure.restrict_compl_add_restrict (μ := law) (s := A n) (hA n)
    simpa [add_comm] using h.symm
  have hhead_integrable : ∀ n, Integrable test (head n) := by
    intro n
    dsimp [head]
    apply VPSP.G2_3BoundedObservableFiniteTailCorollary20260919.integrable_unitBL_test_of_finite_measure
      (mu := law.restrict (A n)) test htest
    exact measure_lt_top (law.restrict (A n)) Set.univ
  have htail_integrable : ∀ n, Integrable test (tail n) := by
    intro n
    dsimp [tail]
    apply VPSP.G2_3BoundedObservableFiniteTailCorollary20260919.integrable_unitBL_test_of_finite_measure
      (mu := law.restrict (A n)ᶜ) test htest
    exact measure_lt_top (law.restrict (A n)ᶜ) Set.univ
  have htail_norm_integrable : ∀ n,
      Integrable (fun x => ‖test x‖) (tail n) := by
    intro n
    dsimp [tail]
    apply VPSP.G2_3BoundedObservableFiniteTailCorollary20260919.integrable_unitBL_norm_of_finite_measure
      (mu := law.restrict (A n)ᶜ) test htest
    exact measure_lt_top (law.restrict (A n)ᶜ) Set.univ
  have htail_one_integrable : ∀ n,
      Integrable (fun _ : X => (1 : ℝ)) (tail n) := by
    intro n
    dsimp [tail]
    apply VPSP.G2_3BoundedObservableFiniteTailCorollary20260919.integrable_one_of_finite_measure
      (mu := law.restrict (A n)ᶜ)
    exact measure_lt_top (law.restrict (A n)ᶜ) Set.univ
  have hlaw_integrable : ∀ _n : ℕ, Integrable test law := by
    intro n
    apply VPSP.G2_3BoundedObservableFiniteTailCorollary20260919.integrable_unitBL_test_of_finite_measure
      (mu := law) test htest
    exact measure_lt_top law Set.univ
  change Tendsto (fun n =>
      (∫ x, test x ∂(fun _ : ℕ => law) n) -
        (∫ x, test x ∂(head n))) atTop (𝓝 0)
  exact (VPSP.G2_3SequenceBLObservableReassembly20260919.tendsto_observable_difference_of_tail_decomposition
      (law := fun _ : ℕ => law) (head := head) (tail := tail) test htest
      hdecomp hlaw_integrable hhead_integrable htail_integrable
      htail_norm_integrable htail_one_integrable htailMass_zero)

end
end VPSP.G2_3RestrictedSequenceBLObservable20260919

#print axioms VPSP.G2_3RestrictedSequenceBLObservable20260919.tendsto_restricted_sequence_observable_difference

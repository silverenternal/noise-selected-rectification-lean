import Research.NoiseSelectedRectification.G2_3ObservableMassFromTailMeasure20260919

/-!
# G2-3 sequence-level BL observable reassembly

This atom gives the sequential form of the tail-measure argument.  For a
sequence of exact decompositions `law n = head n + tail n`, the discrepancy of
any fixed unit bounded-Lipschitz observable tends to zero whenever the tail
masses tend to zero.  Integrability is explicit, so this does not manufacture
an NSR-S decomposition.
-/

namespace VPSP.G2_3SequenceBLObservableReassembly20260919

open Filter MeasureTheory Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

 theorem tendsto_observable_difference_of_tail_decomposition
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law head tail : ℕ → Measure X)
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test)
    (hdecomp : ∀ n, law n = head n + tail n)
    (hlaw_integrable : ∀ n, Integrable test (law n))
    (hhead_integrable : ∀ n, Integrable test (head n))
    (htail_integrable : ∀ n, Integrable test (tail n))
    (htail_norm_integrable : ∀ n, Integrable (fun x => ‖test x‖) (tail n))
    (htail_one_integrable : ∀ n, Integrable (fun _ : X => (1 : ℝ)) (tail n))
    (htailMass_zero : Tendsto (fun n => (tail n).real Set.univ)
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      (∫ x, test x ∂law n) - (∫ x, test x ∂head n)) atTop (𝓝 0) := by
  have hbound : ∀ n,
      |(∫ x, test x ∂law n) - (∫ x, test x ∂head n)|
        ≤ (tail n).real Set.univ := by
    intro n
    have hadd : (∫ x, test x ∂law n) =
        (∫ x, test x ∂head n) + (∫ x, test x ∂tail n) := by
      rw [hdecomp n, MeasureTheory.integral_add_measure (hhead_integrable n)
        (htail_integrable n)]
    have hnorm_le : (∫ x, ‖test x‖ ∂tail n) ≤
        ∫ _x : X, (1 : ℝ) ∂tail n := by
      apply integral_mono_ae (htail_norm_integrable n) (htail_one_integrable n)
      exact Filter.Eventually.of_forall (fun x => htest.1 x)
    have hnorm_le_mass : (∫ x, ‖test x‖ ∂tail n) ≤
        (tail n).real Set.univ := by
      calc
        (∫ x, ‖test x‖ ∂tail n) ≤ ∫ _x : X, (1 : ℝ) ∂tail n := hnorm_le
        _ = (tail n).real Set.univ := by
          simp [MeasureTheory.integral_const]
    calc
      |(∫ x, test x ∂law n) - (∫ x, test x ∂head n)| =
          |∫ x, test x ∂tail n| := by rw [hadd]; ring_nf
      _ = ‖∫ x, test x ∂tail n‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ x, ‖test x‖ ∂tail n := norm_integral_le_integral_norm test
      _ ≤ (tail n).real Set.univ := hnorm_le_mass
  have hneg : Tendsto (fun n => -((tail n).real Set.univ)) atTop (𝓝 0) := by
    simpa using htailMass_zero.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg htailMass_zero
  · filter_upwards [] with n
    exact (abs_le.mp (hbound n)).1
  · filter_upwards [] with n
    exact (abs_le.mp (hbound n)).2

end
end VPSP.G2_3SequenceBLObservableReassembly20260919

#print axioms VPSP.G2_3SequenceBLObservableReassembly20260919.tendsto_observable_difference_of_tail_decomposition

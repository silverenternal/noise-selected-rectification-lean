import Research.NoiseSelectedRectification.P3CompactTimeEvidenceFloor

/-! Fixed-noise continuity for bounded measurable observables.  This strengthens
the weak-curve interface only at a fixed noise scale; it supplies neither a
noise-uniform estimate nor a limiting time evolution. -/

namespace VPSP.P3FixedNoiseBoundedObservableContinuity

open Filter Topology MeasureTheory Set
open VPSP.P3FiniteNoiseCenteredSource VPSP.P3FiniteNoiseEnergyDomination
open VPSP.P3FiniteNoiseProbabilityCurve VPSP.P3CompactTimeEvidenceFloor

noncomputable section

variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  (E : ℝ → X → ℝ) (hEm : ∀ t, Measurable (E t))
  (hEn : ∀ t x, 0 ≤ E t x)
  (hEt : ∀ x, Continuous (fun t => E t x))

include hEm hEn hEt

/-- At a fixed noise scale, every bounded measurable observable has a
continuous normalized expectation.  Unlike weak continuity, the observable
need not itself be continuous in the spatial variable. -/
theorem continuous_normalized_observable
    (ε : ℝ) (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ)
    (C : ℝ) (hφC : ∀ x, ‖φ x‖ ≤ C) :
    Continuous (fun t =>
      (∫ x, φ x * timeEnergyLikelihood E ε t x ∂μ) /
        (∫ x, timeEnergyLikelihood E ε t x ∂μ)) := by
  have hW (x : X) : Continuous (fun t => timeEnergyLikelihood E ε t x) :=
    Real.continuous_exp.comp ((hEt x).neg.div_const _)
  have hnum : Continuous (fun t =>
      ∫ x, φ x * timeEnergyLikelihood E ε t x ∂μ) := by
    apply continuous_of_dominated
      (fun t => hφ.mul (measurable_likelihood E hEm ε t).aestronglyMeasurable)
      (bound := fun _ => C)
    · intro t
      exact Eventually.of_forall (fun x => by
        simp only [Pi.mul_apply]
        rw [norm_mul]
        calc
          ‖φ x‖ * ‖timeEnergyLikelihood E ε t x‖ ≤ ‖φ x‖ * 1 :=
            mul_le_mul_of_nonneg_left
              (norm_timeEnergyLikelihood_le_one (hEn t x)) (norm_nonneg _)
          _ ≤ C := by simpa using hφC x)
    · exact integrable_const _
    · exact Eventually.of_forall (fun x => continuous_const.mul (hW x))
  exact hnum.div (continuous_evidence μ E hEm hEn hEt ε)
    (fun t => (evidence_pos μ E hEm hEn ε t).ne')

/-- The same continuity statement expressed through the actual normalized
probability law. -/
theorem continuous_integral_energyProbabilityLaw
    (ε : ℝ) (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ)
    (C : ℝ) (hφC : ∀ x, ‖φ x‖ ≤ C) :
    Continuous (fun t =>
      ∫ x, φ x ∂(energyProbabilityLaw μ E hEm hEn ε t : Measure X)) := by
  simp_rw [integral_energyProbabilityLaw]
  exact continuous_normalized_observable μ E hEm hEn hEt ε φ hφ C hφC

end
end VPSP.P3FixedNoiseBoundedObservableContinuity

#print axioms VPSP.P3FixedNoiseBoundedObservableContinuity.continuous_normalized_observable
#print axioms VPSP.P3FixedNoiseBoundedObservableContinuity.continuous_integral_energyProbabilityLaw

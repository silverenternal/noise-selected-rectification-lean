import Research.NoiseSelectedRectification.P3FixedNoiseBoundedObservableContinuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform-on-compact finite-noise observable control

At a fixed (possibly zero, totalized) noise scale, the normalized energy
expectation is continuous in time.  Heine--Cantor upgrades this to uniform
continuity on every compact time set.  This is a finite-noise statement only:
the modulus may depend on `ε` and no small-noise or PDE limit is inferred.
-/

namespace VPSP.P3FiniteNoiseUniformCompact

open Filter Topology MeasureTheory Set
open VPSP.P3FiniteNoiseCenteredSource
open VPSP.P3FiniteNoiseEnergyDomination
open VPSP.P3FiniteNoiseProbabilityCurve
open VPSP.P3CompactTimeEvidenceFloor
open VPSP.P3FixedNoiseBoundedObservableContinuity

noncomputable section

namespace FixedMeasure

variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  (E : ℝ → X → ℝ) (hEm : ∀ t, Measurable (E t))
  (hEn : ∀ t x, 0 ≤ E t x)
  (hEt : ∀ x, Continuous (fun t => E t x))

include hEm hEn hEt

/-- A bounded measurable observable of the actual finite-noise energy law is
uniformly continuous in time on every compact set.  The noise scale is fixed;
the theorem makes no assertion about a modulus uniform in `ε`. -/
theorem uniformContinuousOn_normalized_observable
    (ε : ℝ) (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ)
    (C : ℝ) (hφC : ∀ x, ‖φ x‖ ≤ C) (T : Set ℝ) (hT : IsCompact T) :
    UniformContinuousOn
      (fun t =>
        (∫ x, φ x * timeEnergyLikelihood E ε t x ∂μ) /
          (∫ x, timeEnergyLikelihood E ε t x ∂μ)) T := by
  exact hT.uniformContinuousOn_of_continuous
    (continuous_normalized_observable μ E hEm hEn hEt ε φ hφ C hφC).continuousOn

/-- The same compact-time conclusion for expectations under the packaged
probability law. -/
theorem uniformContinuousOn_integral_energyProbabilityLaw
    (ε : ℝ) (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ)
    (C : ℝ) (hφC : ∀ x, ‖φ x‖ ≤ C) (T : Set ℝ) (hT : IsCompact T) :
    UniformContinuousOn
      (fun t => ∫ x, φ x ∂(energyProbabilityLaw μ E hEm hEn ε t : Measure X)) T := by
  exact hT.uniformContinuousOn_of_continuous
    (continuous_integral_energyProbabilityLaw μ E hEm hEn hEt ε φ hφ C hφC).continuousOn

end FixedMeasure

end

#print axioms VPSP.P3FiniteNoiseUniformCompact.FixedMeasure.uniformContinuousOn_normalized_observable
#print axioms VPSP.P3FiniteNoiseUniformCompact.FixedMeasure.uniformContinuousOn_integral_energyProbabilityLaw

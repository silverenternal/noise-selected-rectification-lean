import Research.NoiseSelectedRectification.ScalarObservationDisintegration
import Research.NoiseSelectedRectification.RadialTwistPosteriorVelocityParameterContinuity
import Research.NoiseSelectedRectification.ConditionalVelocityIdentification

/-!
# Fixed-time calibration of the explicit posterior quotient

This file assembles the non-circular fixed-time Bayes argument.  The scalar
observation density and vector marked disintegration are proved in
`ScalarObservationDisintegration`; here the positive full denominator turns
the Bochner numerator into an integrable candidate, and the existing
conditional-expectation uniqueness criterion identifies that candidate.

No conditional-velocity norm estimate is used to establish the candidate's
integrability: it comes from the jointly integrable source--observation
numerator before the quotient is introduced.
-/

namespace VPSP.PosteriorVelocityBayesCalibration

open Set MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.PosteriorMultibranchQuotient
open VPSP.LawBasedOUEnergy
open VPSP.ScalarObservationDisintegration
open VPSP.ConditionalVelocityIdentification

noncomputable section

abbrev Point : Type := ℝ × ℝ

/-- The full positive posterior quotient obeys the exact numerator--
denominator identity pointwise. -/
theorem posteriorDenominatorReal_smul_posteriorVelocity_eq_posteriorNumerator
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : Point) :
    posteriorDenominatorReal κ c t z • posteriorVelocity κ c t z =
      posteriorNumerator κ c t z := by
  unfold posteriorVelocity branchVelocity
  rw [smul_smul]
  have hden : posteriorDenominatorReal κ c t z ≠ 0 :=
    ne_of_gt (posteriorDenominatorReal_pos hc ht z)
  rw [mul_inv_cancel₀ hden, one_smul]

/-- The full Bochner numerator is integrable over observation space.  This is
the Fubini consequence of the jointly integrable source--observation
integrand, so it does not presuppose a conditional expectation. -/
theorem posteriorNumerator_integrable_volume
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    Integrable (posteriorNumerator κ c t) volume := by
  have hjoint := posteriorNumeratorIntegrand_swap_integrable κ hc ht
  change Integrable (fun z : Point =>
    ∫ x : Point, posteriorNumeratorIntegrand κ c t z x ∂
      VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure) volume
  simpa using hjoint.integral_prod_right

/-- At fixed physical `(c,t)`, the explicit quotient is continuous in the
observation.  This specializes the already-proved joint parameter theorem;
it does not postulate quotient regularity. -/
theorem continuous_posteriorVelocity
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    Continuous (posteriorVelocity κ c t) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hparameter :=
    VPSP.RadialTwistPosteriorVelocityParameterContinuity.parameterizedPosteriorVelocity_continuousAt
      (κ := κ) (p := (c, (t, z))) hc ht
  have hfirst_slice : ContinuousAt (fun q : ℝ × Point => (c, q)) (t, z) := by
    fun_prop
  have hfirst := hparameter.comp hfirst_slice
  have hsecond_slice : ContinuousAt (fun q : Point => (t, q)) z := by
    fun_prop
  simpa [Function.comp_def,
    VPSP.RadialTwistPosteriorVelocityParameterContinuity.parameterizedPosteriorVelocity]
    using hfirst.comp hsecond_slice

/-- The full quotient is integrable under the actual observation law.  The
weighted field is pointwise the numerator, and the numerator's integrability
was proved before any quotient or conditional-velocity identification. -/
theorem posteriorVelocity_integrable_observationLaw
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    Integrable (posteriorVelocity κ c t)
      (Measure.map (observation κ c t) sampleMeasure) := by
  rw [map_observation_eq_withDensity_posteriorDenominator κ hc ht]
  have hfinite : ∀ᵐ z : Point ∂volume, posteriorDenominator κ c t z < ∞ :=
    Filter.Eventually.of_forall fun z => (posteriorDenominator_lt_top hc ht z).lt_top
  apply (integrable_withDensity_iff_integrable_smul'
    (measurable_posteriorDenominator κ c t) hfinite).mpr
  apply (integrable_congr ?_).mpr (posteriorNumerator_integrable_volume κ hc ht)
  filter_upwards with z
  change posteriorDenominatorReal κ c t z • posteriorVelocity κ c t z =
    posteriorNumerator κ c t z
  exact posteriorDenominatorReal_smul_posteriorVelocity_eq_posteriorNumerator κ hc ht z

/-- Composition with the observation is integrable under the original sample
law. -/
theorem posteriorVelocity_comp_observation_integrable
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    Integrable (posteriorVelocity κ c t ∘ observation κ c t) sampleMeasure := by
  exact (integrable_map_measure
    (continuous_posteriorVelocity κ hc ht).stronglyMeasurable.aestronglyMeasurable
    (continuous_observation κ c t).measurable.aemeasurable).mp
      (posteriorVelocity_integrable_observationLaw κ hc ht)

/-- The quotient candidate has the same vector integral as the literal
displacement on every measurable observation event.  The proof is a direct
composition of the scalar density, quotient identity, and marked Fubini
identity; it contains no conditional-velocity estimate. -/
theorem posteriorVelocity_preimage_calibration
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    ∀ A : Set Point, MeasurableSet A →
      ∫ ω in (observation κ c t) ⁻¹' A,
        posteriorVelocity κ c t (observation κ c t ω) ∂sampleMeasure =
      ∫ ω in (observation κ c t) ⁻¹' A, displacement κ c ω ∂sampleMeasure := by
  intro A hA
  calc
    ∫ ω in (observation κ c t) ⁻¹' A,
        posteriorVelocity κ c t (observation κ c t ω) ∂sampleMeasure =
      ∫ z in A, posteriorVelocity κ c t z ∂
        Measure.map (observation κ c t) sampleMeasure := by
      symm
      exact MeasureTheory.setIntegral_map hA
        (continuous_posteriorVelocity κ hc ht).stronglyMeasurable.aestronglyMeasurable
        (continuous_observation κ c t).measurable.aemeasurable
    _ = ∫ z in A, posteriorVelocity κ c t z ∂
        volume.withDensity (posteriorDenominator κ c t) := by
      rw [map_observation_eq_withDensity_posteriorDenominator κ hc ht]
    _ = ∫ z in A, posteriorDenominatorReal κ c t z • posteriorVelocity κ c t z ∂volume := by
      have hfinite : ∀ᵐ z : Point ∂volume.restrict A,
          posteriorDenominator κ c t z < ∞ :=
        Filter.Eventually.of_forall fun z => (posteriorDenominator_lt_top hc ht z).lt_top
      simpa only [posteriorDenominatorReal] using
        (setIntegral_withDensity_eq_setIntegral_toReal_smul
          (measurable_posteriorDenominator κ c t) hfinite _ hA)
    _ = ∫ z in A, posteriorNumerator κ c t z ∂volume := by
      apply setIntegral_congr_fun hA
      intro z _
      exact posteriorDenominatorReal_smul_posteriorVelocity_eq_posteriorNumerator κ hc ht z
    _ = ∫ ω in (observation κ c t) ⁻¹' A, displacement κ c ω ∂sampleMeasure := by
      symm
      exact setIntegral_displacement_eq_setIntegral_posteriorNumerator κ hc ht A hA

/-- The explicit positive-noise quotient is the actual fixed-time
conditional barycentric velocity, up to `sampleMeasure`-almost-everywhere
equality.  This is the completed M1 calibration theorem. -/
theorem posteriorVelocity_comp_observation_ae_eq_conditionalVelocity
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    posteriorVelocity κ c t ∘ observation κ c t =ᵐ[sampleMeasure]
      conditionalVelocity κ c t := by
  exact observation_candidate_ae_eq_conditionalVelocity_of_preimage_calibration
    κ c t (posteriorVelocity κ c t)
    (continuous_posteriorVelocity κ hc ht).stronglyMeasurable
    (posteriorVelocity_comp_observation_integrable κ hc ht)
    (posteriorVelocity_preimage_calibration κ hc ht)

end

end VPSP.PosteriorVelocityBayesCalibration

#print axioms
  VPSP.PosteriorVelocityBayesCalibration.posteriorDenominatorReal_smul_posteriorVelocity_eq_posteriorNumerator
#print axioms VPSP.PosteriorVelocityBayesCalibration.posteriorNumerator_integrable_volume
#print axioms VPSP.PosteriorVelocityBayesCalibration.continuous_posteriorVelocity
#print axioms VPSP.PosteriorVelocityBayesCalibration.posteriorVelocity_integrable_observationLaw
#print axioms VPSP.PosteriorVelocityBayesCalibration.posteriorVelocity_comp_observation_integrable
#print axioms VPSP.PosteriorVelocityBayesCalibration.posteriorVelocity_preimage_calibration
#print axioms VPSP.PosteriorVelocityBayesCalibration.posteriorVelocity_comp_observation_ae_eq_conditionalVelocity

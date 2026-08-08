import Research.NoiseSelectedRectification.LawBasedOUEnergy

/-!
# Calibration criterion for an explicit OU posterior velocity

`LawBasedOUEnergy` supplies a fixed-time observation-space representative of
the literal conditional expectation.  The radial posterior quotient is an
independently constructed *candidate* representative.  This file states the
exact verification obligation that identifies the two: equality of vector
integrals on every measurable observation event.

It does not assume that the quotient formula is calibrated.  Proving the
calibration identity from the positive-noise kernel, Fubini, and the concrete
product Gaussian law is the next model-specific result.
-/

namespace VPSP.ConditionalVelocityIdentification

open MeasureTheory Set
open VPSP.LawBasedOUEnergy

noncomputable section

/-- A strongly measurable observation-space candidate is the actual
conditional velocity whenever its pushforward-event integrals agree with the
raw displacement.  This is the precise Bayes/Fubini obligation for identifying
the explicit posterior quotient with the law-level conditional expectation.

The conclusion is deliberately almost-everywhere: conditional expectation is
identified by its probability-law equivalence class.  The theorem does not
provide joint-time measurability, ODE regularity, or a dynamic plan. -/
theorem observation_candidate_ae_eq_conditionalVelocity_of_preimage_calibration
    (κ c t : ℝ) (candidate : Point → Point)
    (hcandidate_measurable : StronglyMeasurable candidate)
    (hcandidate_integrable : Integrable (candidate ∘ observation κ c t) sampleMeasure)
    (hcalibration : ∀ A : Set Point, MeasurableSet A →
      ∫ ω in (observation κ c t) ⁻¹' A, candidate (observation κ c t ω) ∂sampleMeasure =
        ∫ ω in (observation κ c t) ⁻¹' A, displacement κ c ω ∂sampleMeasure) :
    candidate ∘ observation κ c t =ᵐ[sampleMeasure] conditionalVelocity κ c t := by
  refine ae_eq_condExp_of_forall_setIntegral_eq
    (observationSigma_le κ c t)
    ((displacement_memLp_two κ c).integrable (by norm_num))
    (fun _ _ _ => hcandidate_integrable.integrableOn)
    ?_ ?_
  · intro s hs _
    change ∃ A : Set Point, MeasurableSet A ∧ (observation κ c t) ⁻¹' A = s at hs
    rcases hs with ⟨A, hA, rfl⟩
    exact hcalibration A hA
  · change AEStronglyMeasurable[
      MeasurableSpace.comap (observation κ c t) inferInstance]
      (candidate ∘ observation κ c t) sampleMeasure
    exact (hcandidate_measurable.comp_measurable
      (comap_measurable (observation κ c t))).aestronglyMeasurable

end

end VPSP.ConditionalVelocityIdentification

#print axioms
  VPSP.ConditionalVelocityIdentification.observation_candidate_ae_eq_conditionalVelocity_of_preimage_calibration

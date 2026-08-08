import Research.NoiseSelectedRectification.PreterminalBorelWeakContinuity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Narrow continuity of the explicit preterminal observation laws

The observation path is continuous for every Gaussian sample.  Since bounded
continuous test functions are uniformly dominated by their sup norm, dominated
convergence upgrades this pathwise fact to narrow continuity of the pushed
forward probability laws.  This is a law statement: it makes no claim about a
deterministic flow, a superposition plan, or a terminal trace.
-/

namespace VPSP.PreterminalObservationLaw

open MeasureTheory Set
open VPSP.LawBasedOUEnergy
open VPSP.ConditionalVelocityContinuityEquation
open VPSP.CalibratedPosteriorAction
open VPSP.JointConditionalVelocityRepresentative

noncomputable section

/-- The law of the literal OU observation at one time. -/
def observationLaw (κ c t : ℝ) : ProbabilityMeasure Point :=
  ⟨Measure.map (observation κ c t) sampleMeasure,
    Measure.isProbabilityMeasure_map (continuous_observation κ c t).measurable.aemeasurable⟩

@[simp] theorem observationLaw_toMeasure (κ c t : ℝ) :
    (observationLaw κ c t : Measure Point) = Measure.map (observation κ c t) sampleMeasure := rfl

/-- Bounded continuous observables may be evaluated before or after pushing
the Gaussian sample law through the observation map. -/
theorem integral_observationLaw_eq_sample
    (f : BoundedContinuousFunction Point ℝ) (κ c t : ℝ) :
    (∫ z : Point, f z ∂(observationLaw κ c t : Measure Point)) =
      ∫ ω : Sample, f (observation κ c t ω) ∂sampleMeasure := by
  rw [observationLaw_toMeasure]
  exact integral_map_of_stronglyMeasurable
    (continuous_observation κ c t).measurable f.continuous.stronglyMeasurable

/-- Pathwise continuity plus the bounded-continuous test norm gives
continuity of every pushed-forward observable integral. -/
theorem continuous_integral_observationLaw
    (f : BoundedContinuousFunction Point ℝ) (κ c : ℝ) :
    Continuous (fun t : ℝ => ∫ z : Point, f z ∂(observationLaw κ c t : Measure Point)) := by
  rw [continuous_iff_continuousAt]
  intro t
  change Filter.Tendsto
    (fun r : ℝ => ∫ z : Point, f z ∂(observationLaw κ c r : Measure Point))
    (nhds t) (nhds (∫ z : Point, f z ∂(observationLaw κ c t : Measure Point)))
  simp_rw [integral_observationLaw_eq_sample]
  let F : ℝ → Sample → ℝ := fun r ω => f (observation κ c r ω)
  have hmeas : ∀ᶠ r : ℝ in nhds t, AEStronglyMeasurable (F r) sampleMeasure :=
    Filter.Eventually.of_forall fun r =>
      (f.continuous.comp (continuous_observation κ c r)).stronglyMeasurable.aestronglyMeasurable
  have hbound : ∀ᶠ r : ℝ in nhds t, ∀ᵐ ω : Sample ∂sampleMeasure,
      ‖F r ω‖ ≤ (fun _ : Sample => ‖f‖) ω :=
    Filter.Eventually.of_forall fun r => Filter.Eventually.of_forall fun ω =>
      show ‖F r ω‖ ≤ (fun _ : Sample => ‖f‖) ω from
        f.norm_coe_le_norm (observation κ c r ω)
  have hintegrable : Integrable (fun _ : Sample => ‖f‖) sampleMeasure := by
    exact integrable_const (‖f‖ : ℝ)
  have hpointwise : ∀ᵐ ω : Sample ∂sampleMeasure,
      Filter.Tendsto (fun r : ℝ => F r ω) (nhds t) (nhds (F t ω)) :=
    Filter.Eventually.of_forall fun ω =>
      (f.continuous.comp
        (VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test.continuous_observation_path
          κ c ω)).continuousAt
  simpa only [F] using tendsto_integral_filter_of_dominated_convergence
    (μ := sampleMeasure) (fun _ : Sample => ‖f‖) hmeas hbound hintegrable hpointwise

/-- The literal OU observation laws form a narrowly continuous curve of
probability measures.  This supplies one of the hypotheses required before a
later dynamic-plan/superposition construction can be instantiated. -/
theorem continuous_observationLaw (κ c : ℝ) :
    Continuous (observationLaw κ c) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  exact continuous_integral_observationLaw f κ c

/-- Quadratic norm of the jointly Borel preterminal velocity on observation
space.  It is defined independently of a sample-level conditional-expectation
version. -/
def preterminalVelocitySquared (κ c T t : ℝ) (z : Point) : ℝ :=
  ‖preterminalRepresentative κ c T (t, z)‖ ^ 2

theorem continuous_preterminalVelocitySquared
    {κ c T t : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    Continuous (preterminalVelocitySquared κ c T t) := by
  unfold preterminalVelocitySquared
  exact (((continuous_preterminalRepresentative hc hT0 hT).comp
    (continuous_const.prodMk continuous_id)).norm).pow 2

/-- The sample-side action density is exactly the action of the explicit
Borel field against the moving observation law.  This is a pushforward
identity, not an integration of time-varying conditional-expectation
representatives. -/
theorem preterminalActionDensity_eq_observationLaw_action
    (κ : ℝ) {c T t : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    preterminalActionDensity κ c T t =
      ∫ z : Point, preterminalVelocitySquared κ c T t z ∂
        (observationLaw κ c t : Measure Point) := by
  unfold preterminalActionDensity preterminalSampleQuadraticAction
    preterminalSampleVelocity preterminalVelocitySquared
  rw [observationLaw_toMeasure]
  symm
  exact integral_map_of_stronglyMeasurable
    (continuous_observation κ c t).measurable
    (continuous_preterminalVelocitySquared hc hT0 hT).stronglyMeasurable

/-- Compact-strip action transferred all the way to `dt d rho_(c,t)`, where
the explicit Borel field is the one used in the weak continuity equation. -/
theorem setIntegral_observationLaw_action_eq_timeAction
    (κ : ℝ) {c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    ∫ t in Icc 0 T,
      ∫ z : Point, preterminalVelocitySquared κ c T t z ∂
        (observationLaw κ c t : Measure Point) ∂volume =
      ∫ t in Icc 0 T, preterminalActionDensity κ c T t ∂volume := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  exact (preterminalActionDensity_eq_observationLaw_action κ hc hT0 hT).symm

/-- The moving-law quadratic action density is genuinely integrable on the
compact strip, rather than merely having a formally written set integral. -/
theorem integrableOn_observationLaw_action
    (κ : ℝ) {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    IntegrableOn (fun t : ℝ =>
      ∫ z : Point, preterminalVelocitySquared κ c T t z ∂
        (observationLaw κ c t : Measure Point)) (Icc 0 T) volume := by
  have heq : (fun t : ℝ =>
      ∫ z : Point, preterminalVelocitySquared κ c T t z ∂
        (observationLaw κ c t : Measure Point)) =
      preterminalActionDensity κ c T := by
    funext t
    exact (preterminalActionDensity_eq_observationLaw_action κ hc hT0 hT).symm
  rw [heq]
  exact integrableOn_preterminalActionDensity κ hc hc1 hT0 hT

/-- Finite compact-preterminal action on the actual moving observation laws. -/
theorem setIntegral_observationLaw_action_le_time_budget
    (κ : ℝ) {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    ∫ t in Icc 0 T,
      ∫ z : Point, preterminalVelocitySquared κ c T t z ∂
        (observationLaw κ c t : Measure Point) ∂volume ≤
      T * lawActionBudget ^ 2 := by
  rw [setIntegral_observationLaw_action_eq_timeAction κ hc hT0 hT]
  exact setIntegral_preterminalActionDensity_le_time_budget κ hc hc1 hT0 hT

end

end VPSP.PreterminalObservationLaw

#print axioms VPSP.PreterminalObservationLaw.continuous_observationLaw
#print axioms VPSP.PreterminalObservationLaw.preterminalActionDensity_eq_observationLaw_action
#print axioms VPSP.PreterminalObservationLaw.integrableOn_observationLaw_action
#print axioms VPSP.PreterminalObservationLaw.setIntegral_observationLaw_action_le_time_budget

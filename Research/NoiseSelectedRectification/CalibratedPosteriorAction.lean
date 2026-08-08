import Research.NoiseSelectedRectification.PosteriorVelocityBayesCalibration
import Research.NoiseSelectedRectification.JointConditionalVelocityRepresentative
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Calibrated compact-preterminal action of the explicit posterior quotient

This module is the law-to-field action bridge following M1.  The explicit
posterior quotient is first made jointly Borel by the clipped representative;
M1 then identifies each physical time slice with the conditional velocity.
Only after both facts are available do we use Tonelli/Fubini to state a
genuine spacetime action bound on every compact interval `Icc 0 T`, `T < 1`.

Nothing here claims a terminal-time action bound, a dynamic plan, or a
regular-Lagrangian flow.  The endpoint and joint-null-set questions remain
separate obligations.
-/

namespace VPSP.CalibratedPosteriorAction

open MeasureTheory Set Topology
open scoped ENNReal
open VPSP.LawBasedOUEnergy
open VPSP.PosteriorVelocityBayesCalibration
open VPSP.JointConditionalVelocityRepresentative
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoiseNumerator

noncomputable section

/-- Evaluate the clipped Borel posterior representative on the actual
sample-space observation at the corresponding time. -/
def preterminalSampleVelocity (κ c T : ℝ) (p : ℝ × Sample) : LawBasedOUEnergy.Point :=
  preterminalRepresentative κ c T (p.1, observation κ c p.1 p.2)

/-- The observation map with time retained as a genuine joint variable. -/
def observationOverTime (κ c : ℝ) (p : ℝ × Sample) : LawBasedOUEnergy.Point :=
  observation κ c p.1 p.2

theorem continuous_observationOverTime (κ c : ℝ) :
    Continuous (observationOverTime κ c) := by
  change Continuous (fun p : ℝ × Sample =>
    (1 - p.1) • (ouRetainedScale c • p.2.1 + Real.sqrt c • p.2.2) +
      p.1 • affineRadialTwist κ p.2.1)
  have hx : Continuous (fun p : ℝ × Sample => p.2.1) := continuous_snd.fst
  have hw : Continuous (fun p : ℝ × Sample => p.2.2) := continuous_snd.snd
  have hrefreshed : Continuous (fun p : ℝ × Sample =>
      ouRetainedScale c • p.2.1 + Real.sqrt c • p.2.2) := by
    exact (hx.const_smul (ouRetainedScale c : ℝ)).add
      (hw.const_smul (Real.sqrt c : ℝ))
  have htarget : Continuous (fun p : ℝ × Sample => affineRadialTwist κ p.2.1) :=
    (continuous_affineRadialTwist κ).comp hx
  have hleft : Continuous (fun p : ℝ × Sample => (1 : ℝ) - p.1) :=
    continuous_const.sub continuous_fst
  have htime : Continuous (fun p : ℝ × Sample => p.1) := continuous_fst
  exact (hleft.smul hrefreshed).add (htime.smul htarget)

/-- Joint continuity gives a literal Borel/strongly-measurable spacetime
field, rather than an unquantified family of fixed-time AE representatives. -/
theorem continuous_preterminalSampleVelocity
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    Continuous (preterminalSampleVelocity κ c T) := by
  unfold preterminalSampleVelocity
  exact (continuous_preterminalRepresentative hc hT0 hT).comp
    (continuous_fst.prodMk (continuous_observationOverTime κ c))

theorem stronglyMeasurable_preterminalSampleVelocity
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    StronglyMeasurable (preterminalSampleVelocity κ c T) :=
  (continuous_preterminalSampleVelocity hc hT0 hT).stronglyMeasurable

/-- Quadratic sample action of the explicit, jointly Borel field. -/
def preterminalSampleQuadraticAction (κ c T : ℝ) (p : ℝ × Sample) : ℝ :=
  ‖preterminalSampleVelocity κ c T p‖ ^ 2

theorem continuous_preterminalSampleQuadraticAction
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    Continuous (preterminalSampleQuadraticAction κ c T) := by
  unfold preterminalSampleQuadraticAction
  exact ((continuous_preterminalSampleVelocity hc hT0 hT).norm).pow 2

/-- The slice action is an actual Bochner integral over the original sample
law.  Its measurability below comes from a joint continuous integrand. -/
def preterminalActionDensity (κ c T : ℝ) (t : ℝ) : ℝ :=
  ∫ ω : Sample, preterminalSampleQuadraticAction κ c T (t, ω) ∂sampleMeasure

theorem stronglyMeasurable_preterminalActionDensity
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    StronglyMeasurable (preterminalActionDensity κ c T) := by
  letI : IsFiniteMeasure sampleMeasure := by infer_instance
  unfold preterminalActionDensity
  simpa using
    (continuous_preterminalSampleQuadraticAction hc hT0 hT).stronglyMeasurable.integral_prod_right'

/-- On the physical strip, time clipping disappears before applying M1. -/
theorem preterminalSampleVelocity_eq_posteriorVelocity_on_strip
    {κ c T t : ℝ} {ω : Sample} (ht : t ∈ Icc 0 T) :
    preterminalSampleVelocity κ c T (t, ω) =
      posteriorVelocity κ c t (observation κ c t ω) := by
  unfold preterminalSampleVelocity
  exact preterminalRepresentative_eq_posteriorVelocity_on_strip ht

/-- M1 transfers the fixed-time action of the explicit field to the genuine
conditional velocity.  The theorem is deliberately slice-local: the
spacetime statement below supplies the missing measurable/Fubini assembly. -/
theorem preterminalActionDensity_eq_conditionalVelocity_squared_action
    (κ : ℝ) {c T t : ℝ} (hc : 0 < c) (hT : T < 1) (ht : t ∈ Icc 0 T) :
    preterminalActionDensity κ c T t =
      ∫ ω : Sample, ‖conditionalVelocity κ c t ω‖ ^ 2 ∂sampleMeasure := by
  unfold preterminalActionDensity preterminalSampleQuadraticAction
  apply integral_congr_ae
  have hcal := posteriorVelocity_comp_observation_ae_eq_conditionalVelocity
    κ hc (ht.2.trans_lt hT)
  filter_upwards [hcal] with ω hω
  rw [preterminalSampleVelocity_eq_posteriorVelocity_on_strip ht]
  simpa only [Function.comp_apply] using
    congrArg (fun v : LawBasedOUEnergy.Point => ‖v‖ ^ 2) hω

/-- For the genuine conditional velocity, the real `L²` norm is exactly the
square root of the quadratic action.  This is kept explicit so that the
subsequent bound controls an actual integral, not merely a norm symbol. -/
theorem conditionalVelocity_squared_action_eq_lpNorm_sq
    (κ c t : ℝ) :
    (∫ ω : Sample, ‖conditionalVelocity κ c t ω‖ ^ 2 ∂sampleMeasure) =
      (lpNorm (conditionalVelocity κ c t) (2 : ℝ≥0∞) sampleMeasure) ^ 2 := by
  let action : ℝ := ∫ ω : Sample, ‖conditionalVelocity κ c t ω‖ ^ 2 ∂sampleMeasure
  have haction_nonneg : 0 ≤ action := by
    dsimp [action]
    exact integral_nonneg fun _ => sq_nonneg _
  have hnorm_formula := lpNorm_eq_integral_norm_rpow_toReal
    (p := (2 : ℝ≥0∞)) (f := conditionalVelocity κ c t)
    (by norm_num) (by simp) (conditionalVelocity_memLp_two κ c t).1
  have hroot_sq : action = (action ^ ((2 : ℝ)⁻¹)) ^ 2 := by
    symm
    exact Real.rpow_inv_natCast_pow haction_nonneg (by norm_num)
  calc
    action = (action ^ ((2 : ℝ)⁻¹)) ^ 2 := hroot_sq
    _ = (lpNorm (conditionalVelocity κ c t) (2 : ℝ≥0∞) sampleMeasure) ^ 2 := by
      rw [hnorm_formula]
      norm_num [action]

theorem preterminalActionDensity_nonneg (κ c T t : ℝ) :
    0 ≤ preterminalActionDensity κ c T t := by
  unfold preterminalActionDensity preterminalSampleQuadraticAction
  exact integral_nonneg fun _ => sq_nonneg _

/-- The calibrated slice action inherits the uniform law-level `L²` budget.
The inequality is valid only on the stated physical strip, where clipping is
identity and M1 supplies the fixed-time AE equality. -/
theorem preterminalActionDensity_le_lawActionBudget_squared
    (κ : ℝ) {c T t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hT : T < 1)
    (ht : t ∈ Icc 0 T) :
    preterminalActionDensity κ c T t ≤ lawActionBudget ^ 2 := by
  calc
    preterminalActionDensity κ c T t =
        ∫ ω : Sample, ‖conditionalVelocity κ c t ω‖ ^ 2 ∂sampleMeasure :=
      preterminalActionDensity_eq_conditionalVelocity_squared_action κ hc hT ht
    _ = (lpNorm (conditionalVelocity κ c t) (2 : ℝ≥0∞) sampleMeasure) ^ 2 :=
      conditionalVelocity_squared_action_eq_lpNorm_sq κ c t
    _ ≤ lawActionBudget ^ 2 :=
      conditionalVelocity_squared_action_le_lawActionBudget κ hc.le hc1 t

/-- The time action density is integrable on each compact preterminal strip.
This is a genuine integrability statement under the restricted time measure,
not merely a pointwise family of finite bounds. -/
theorem integrableOn_preterminalActionDensity
    (κ : ℝ) {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    IntegrableOn (preterminalActionDensity κ c T) (Icc 0 T) volume := by
  refine (integrableOn_lawActionBudget_squared (T := T)).mono'
    ((MeasureTheory.StronglyMeasurable.aestronglyMeasurable
      (stronglyMeasurable_preterminalActionDensity (κ := κ) hc hT0 hT)).restrict) ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 <| Filter.Eventually.of_forall fun t ht => ?_
  rw [Real.norm_eq_abs,
    abs_of_nonneg (preterminalActionDensity_nonneg κ c T t)]
  exact preterminalActionDensity_le_lawActionBudget_squared κ hc hc1 hT ht

/-- Each physical time slice of the explicit quadratic field is integrable.
This uses the calibrated M1 equality to transfer the already-proved `L²`
integrability of the conditional velocity; it is not inferred from the value
of a possibly non-integrable Bochner integral. -/
theorem integrable_preterminalSampleQuadraticAction_slice
    (κ : ℝ) {c T t : ℝ} (hc : 0 < c) (hT : T < 1) (ht : t ∈ Icc 0 T) :
    Integrable (fun ω : Sample => preterminalSampleQuadraticAction κ c T (t, ω))
      sampleMeasure := by
  apply (integrable_congr ?_).mpr
    ((conditionalVelocity_memLp_two κ c t).integrable_norm_pow (by norm_num))
  have hcal := posteriorVelocity_comp_observation_ae_eq_conditionalVelocity
    κ hc (ht.2.trans_lt hT)
  filter_upwards [hcal] with ω hω
  rw [preterminalSampleQuadraticAction,
    preterminalSampleVelocity_eq_posteriorVelocity_on_strip ht]
  simpa only [Function.comp_apply] using
    congrArg (fun v : LawBasedOUEnergy.Point => ‖v‖ ^ 2) hω

/-- The nonnegative joint action is integrable under the restricted time
product measure.  The proof invokes the product-integrability criterion with
a jointly continuous field, its calibrated slice integrability, and the
already established integrable time action density. -/
theorem integrable_preterminalSampleQuadraticAction_prod
    (κ : ℝ) {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    Integrable (preterminalSampleQuadraticAction κ c T)
      ((volume.restrict (Icc 0 T)).prod sampleMeasure) := by
  letI : IsFiniteMeasure sampleMeasure := by infer_instance
  have hmeas : AEStronglyMeasurable (preterminalSampleQuadraticAction κ c T)
      ((volume.restrict (Icc 0 T)).prod sampleMeasure) :=
    (continuous_preterminalSampleQuadraticAction hc hT0 hT).stronglyMeasurable.aestronglyMeasurable
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Icc).2 <|
      Filter.Eventually.of_forall fun t ht => ?_
    exact integrable_preterminalSampleQuadraticAction_slice κ hc hT ht
  · have hnorm_density :
        (fun t : ℝ => ∫ ω : Sample,
          ‖preterminalSampleQuadraticAction κ c T (t, ω)‖ ∂sampleMeasure) =
          preterminalActionDensity κ c T := by
      funext t
      unfold preterminalActionDensity preterminalSampleQuadraticAction
      apply integral_congr_ae
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm_density]
    exact integrableOn_preterminalActionDensity κ hc hc1 hT0 hT

/-- Fubini/Tonelli assembly of the calibrated action: the compact-strip time
integral of the slice action is exactly the product-space integral of the
jointly Borel quadratic field.  Thus no conclusion is obtained by silently
integrating unrelated fixed-time null-set equalities. -/
theorem setIntegral_preterminalActionDensity_eq_jointIntegral
    (κ : ℝ) {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    ∫ t in Icc 0 T, preterminalActionDensity κ c T t ∂volume =
      ∫ p : ℝ × Sample, preterminalSampleQuadraticAction κ c T p ∂
        ((volume.restrict (Icc 0 T)).prod sampleMeasure) := by
  letI : IsFiniteMeasure sampleMeasure := by infer_instance
  simpa only [preterminalActionDensity] using
    (integral_prod (preterminalSampleQuadraticAction κ c T)
      (integrable_preterminalSampleQuadraticAction_prod κ hc hc1 hT0 hT)).symm

/-- Final compact-preterminal law-to-field action estimate.  It applies to
the explicit quotient itself evaluated on the observation process, and has a
joint Borel representative plus an explicit Fubini witness. -/
theorem setIntegral_preterminalActionDensity_le_time_budget
    (κ : ℝ) {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    ∫ t in Icc 0 T, preterminalActionDensity κ c T t ∂volume ≤
      T * lawActionBudget ^ 2 := by
  calc
    ∫ t in Icc 0 T, preterminalActionDensity κ c T t ∂volume ≤
        ∫ _ in Icc 0 T, lawActionBudget ^ 2 ∂volume :=
      setIntegral_mono_on
        (integrableOn_preterminalActionDensity κ hc hc1 hT0 hT)
        (integrableOn_lawActionBudget_squared (T := T)) measurableSet_Icc
        (fun t ht => preterminalActionDensity_le_lawActionBudget_squared κ hc hc1 hT ht)
    _ = T * lawActionBudget ^ 2 := setIntegral_lawActionBudget_squared hT0

end

end VPSP.CalibratedPosteriorAction

#print axioms VPSP.CalibratedPosteriorAction.continuous_preterminalSampleVelocity
#print axioms VPSP.CalibratedPosteriorAction.stronglyMeasurable_preterminalActionDensity
#print axioms VPSP.CalibratedPosteriorAction.preterminalActionDensity_eq_conditionalVelocity_squared_action
#print axioms VPSP.CalibratedPosteriorAction.integrable_preterminalSampleQuadraticAction_prod
#print axioms VPSP.CalibratedPosteriorAction.setIntegral_preterminalActionDensity_eq_jointIntegral
#print axioms VPSP.CalibratedPosteriorAction.setIntegral_preterminalActionDensity_le_time_budget

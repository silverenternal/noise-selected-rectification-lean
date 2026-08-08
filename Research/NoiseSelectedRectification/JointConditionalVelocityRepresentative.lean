import Research.NoiseSelectedRectification.LawBasedOUEnergy
import Research.NoiseSelectedRectification.RadialTwistPosteriorVelocityParameterContinuity
import Research.NoiseSelectedRectification.PosteriorVelocityBayesCalibration

/-!
# Joint preterminal representative for the explicit radial posterior quotient

For each fixed positive refresh level, the full-branch radial posterior
quotient is an explicit function of time and observation.  This file turns
the existing *local* parameter-continuity theorem into a single Borel (indeed
continuous) field on every compact preterminal strip.

The construction is deliberately independent of the construction of
Bayes/Fubini calibration.  Once M1 is imported, its fixed-time theorem
calibrates this explicit Borel quotient on every slice, and hence yields a
nested-a.e. statement on every compact preterminal strip.  This is not yet a
product-a.e. statement on time--sample space: the literal fixed-time
`condExp` representative has not been selected jointly measurably in
`(t, omega)`.  The exact boundary is kept explicit below rather than being
hidden by an invalid Fubini reversal.

The time clipping is not a change of the field on `[0,T]`: it is the explicit
Borel extension needed to avoid the false claim that a field defined only on
`t < 1` is automatically globally measurable on `ℝ × ℝ²`.
-/

namespace VPSP.JointConditionalVelocityRepresentative

open MeasureTheory Set Topology
open scoped ENNReal
open VPSP.LawBasedOUEnergy
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorVelocityParameterContinuity

noncomputable section

/-- Time paired with an observation point. -/
abbrev TimeObservation : Type := ℝ × (ℝ × ℝ)

/-- Clip a time to the physical compact strip `[0,T]`. -/
def clippedTime (T t : ℝ) : ℝ := max 0 (min t T)

/-- An everywhere-defined extension of the full-branch posterior quotient.
On the physical strip `[0,T]` it is exactly `posteriorVelocity`; outside, it
uses the nearest preterminal time rather than pretending that the posterior
formula has been calibrated or physically interpreted there. -/
def preterminalRepresentative (κ c T : ℝ) (p : TimeObservation) : ℝ × ℝ :=
  posteriorVelocity κ c (clippedTime T p.1) p.2

theorem clippedTime_mem_Icc {T t : ℝ} (hT0 : 0 ≤ T) :
    clippedTime T t ∈ Icc 0 T := by
  constructor
  · exact le_max_left _ _
  · exact max_le hT0 (min_le_right _ _)

theorem clippedTime_eq_of_mem_Icc {T t : ℝ} (ht : t ∈ Icc 0 T) :
    clippedTime T t = t := by
  unfold clippedTime
  rw [min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_clippedTime (T : ℝ) :
    Continuous (fun p : TimeObservation => clippedTime T p.1) := by
  unfold clippedTime
  exact continuous_const.max (continuous_fst.min continuous_const)

theorem continuous_parameterEmbedding (c T : ℝ) :
    Continuous (fun p : TimeObservation =>
      (Prod.mk c (Prod.mk (clippedTime T p.1) p.2) : PosteriorParameter)) := by
  exact continuous_const.prodMk
    ((continuous_clippedTime T).prodMk continuous_snd)

/-- The clipped full-branch quotient is jointly continuous, hence Borel and
strongly measurable, on all time-observation space.  Positive noise and the
strictly preterminal upper bound are the only analytic conditions used. -/
theorem continuous_preterminalRepresentative
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    Continuous (preterminalRepresentative κ c T) := by
  rw [continuous_iff_continuousAt]
  intro p
  let embedding : TimeObservation → PosteriorParameter := fun q =>
    (Prod.mk c (Prod.mk (clippedTime T q.1) q.2) : PosteriorParameter)
  have hclip : clippedTime T p.1 < 1 :=
    (clippedTime_mem_Icc hT0).2.trans_lt hT
  have houter := parameterizedPosteriorVelocity_continuousAt
    (κ := κ) (p := embedding p) hc hclip
  have hinter : ContinuousAt embedding p := by
    simpa [embedding] using (continuous_parameterEmbedding c T).continuousAt
  change ContinuousAt (fun q : TimeObservation =>
    posteriorVelocity κ c (clippedTime T q.1) q.2) p
  simpa [preterminalRepresentative, parameterizedPosteriorVelocity,
    embedding, Function.comp_def] using houter.comp hinter

theorem measurable_preterminalRepresentative
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    Measurable (preterminalRepresentative κ c T) :=
  (continuous_preterminalRepresentative hc hT0 hT).measurable

theorem stronglyMeasurable_preterminalRepresentative
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    StronglyMeasurable (preterminalRepresentative κ c T) :=
  (continuous_preterminalRepresentative hc hT0 hT).stronglyMeasurable

/-- On the intended strip, clipping does not alter the explicit quotient. -/
theorem preterminalRepresentative_eq_posteriorVelocity_on_strip
    {κ c T t : ℝ} {z : ℝ × ℝ} (ht : t ∈ Icc 0 T) :
    preterminalRepresentative κ c T (t, z) = posteriorVelocity κ c t z := by
  rw [preterminalRepresentative, clippedTime_eq_of_mem_Icc ht]

/-- Representatives attached to two compact strips are literally compatible
on their overlap.  This is the concrete countable-exhaustion gluing datum;
no choice of fixed-time Doob--Dynkin representatives is involved. -/
theorem preterminalRepresentatives_agree_on_overlap
    {κ c S T t : ℝ} {z : ℝ × ℝ}
    (htS : t ∈ Icc 0 S) (htT : t ∈ Icc 0 T) :
    preterminalRepresentative κ c S (t, z) =
      preterminalRepresentative κ c T (t, z) := by
  rw [preterminalRepresentative_eq_posteriorVelocity_on_strip htS,
    preterminalRepresentative_eq_posteriorVelocity_on_strip htT]

/-- M1 calibrates the already constructed Borel quotient on each physical
time slice.  This uses neither a fresh Doob--Dynkin choice nor a continuity
claim about the selected `condExp` version. -/
theorem preterminalRepresentative_comp_observation_ae_eq_conditionalVelocity
    {κ c T t : ℝ} (hc : 0 < c) (hT : T < 1) (ht : t ∈ Icc 0 T) :
    (fun ω => preterminalRepresentative κ c T (t, observation κ c t ω))
      =ᵐ[sampleMeasure] conditionalVelocity κ c t := by
  have htlt : t < 1 := ht.2.trans_lt hT
  have hcalibration :=
    VPSP.PosteriorVelocityBayesCalibration.posteriorVelocity_comp_observation_ae_eq_conditionalVelocity
      κ hc htlt
  have hrepresentative :
      (fun ω => preterminalRepresentative κ c T (t, observation κ c t ω)) =
        posteriorVelocity κ c t ∘ observation κ c t := by
    funext ω
    simpa only [Function.comp_apply] using
      (preterminalRepresentative_eq_posteriorVelocity_on_strip
        (κ := κ) (c := c) (T := T) (t := t)
        (z := observation κ c t ω) ht)
  rw [hrepresentative]
  exact hcalibration

/-- The fixed-time calibration holds for almost every time on the restricted
strip.  Its quantifier order is deliberate: it is the strongest statement
available without a jointly measurable version of the time-indexed
conditional expectation. -/
theorem preterminalRepresentative_comp_observation_nested_ae_eq_conditionalVelocity
    {κ c T : ℝ} (hc : 0 < c) (hT : T < 1) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      (fun ω => preterminalRepresentative κ c T (t, observation κ c t ω))
        =ᵐ[sampleMeasure] conditionalVelocity κ c t := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact preterminalRepresentative_comp_observation_ae_eq_conditionalVelocity hc hT ht

/-- Slice-wise action is transferred exactly from the literal conditional
velocity to the explicit quotient.  The proof keeps the `lpNorm` definition
honest by transporting both a.e.-strong measurability and `eLpNorm` through
the M1 calibration. -/
theorem lpNorm_preterminalRepresentative_comp_observation_eq_conditionalVelocity
    {κ c T t : ℝ} (hc : 0 < c) (hT : T < 1) (ht : t ∈ Icc 0 T) :
    lpNorm (fun ω => preterminalRepresentative κ c T (t, observation κ c t ω))
      (2 : ℝ≥0∞) sampleMeasure =
      lpNorm (conditionalVelocity κ c t) (2 : ℝ≥0∞) sampleMeasure := by
  have hcalibration :=
    preterminalRepresentative_comp_observation_ae_eq_conditionalVelocity
      (κ := κ) hc hT ht
  have hright : AEStronglyMeasurable (conditionalVelocity κ c t) sampleMeasure :=
    (conditionalVelocity_memLp_two κ c t).aestronglyMeasurable
  have hleft : AEStronglyMeasurable
      (fun ω => preterminalRepresentative κ c T (t, observation κ c t ω)) sampleMeasure :=
    (aestronglyMeasurable_congr hcalibration).mpr hright
  unfold lpNorm
  rw [if_pos hleft, if_pos hright]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae hcalibration)

/-- The exact law-level quadratic-action envelope supplied by
`LawBasedOUEnergy`.  It is independent of time and valid for every
`0 ≤ c ≤ 1`. -/
def lawActionBudget : ℝ :=
  3 * lpNorm sourceX (2 : ℝ≥0∞) sampleMeasure +
    lpNorm sourceW (2 : ℝ≥0∞) sampleMeasure

theorem conditionalVelocity_action_le_lawActionBudget
    (κ : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : ℝ) :
    lpNorm (conditionalVelocity κ c t) (2 : ℝ≥0∞) sampleMeasure ≤
      lawActionBudget := by
  exact conditionalVelocity_action_le_uniform_budget κ hc0 hc1 t

theorem conditionalVelocity_squared_action_le_lawActionBudget
    (κ : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : ℝ) :
    (lpNorm (conditionalVelocity κ c t) (2 : ℝ≥0∞) sampleMeasure) ^ 2 ≤
      lawActionBudget ^ 2 := by
  exact pow_le_pow_left₀ lpNorm_nonneg
    (conditionalVelocity_action_le_lawActionBudget κ hc0 hc1 t) 2

/-- The fixed-time `L²` action bound now belongs to the explicit quotient
composed with the observation, not just to the chosen conditional-expectation
representative.  This is a slice statement; it must not be summed over time
until the outstanding joint-time measurability/disintegration theorem is
proved. -/
theorem preterminalRepresentative_comp_observation_action_le_lawActionBudget
    {κ c T t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hT : T < 1)
    (ht : t ∈ Icc 0 T) :
    lpNorm (fun ω => preterminalRepresentative κ c T (t, observation κ c t ω))
      (2 : ℝ≥0∞) sampleMeasure ≤ lawActionBudget := by
  rw [lpNorm_preterminalRepresentative_comp_observation_eq_conditionalVelocity hc hT ht]
  exact conditionalVelocity_action_le_lawActionBudget κ hc.le hc1 t

/-- On a compact preterminal strip, the explicit quotient obeys the finite
law-level action bound for almost every time.  This is the usable output of
fixed-time calibration plus Fubini in its valid direction; it is not yet a
single product-a.e. equality with the raw `condExp` field. -/
theorem preterminalRepresentative_comp_observation_nested_ae_action_le_lawActionBudget
    {κ c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hT : T < 1) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      lpNorm (fun ω => preterminalRepresentative κ c T (t, observation κ c t ω))
        (2 : ℝ≥0∞) sampleMeasure ≤ lawActionBudget := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact preterminalRepresentative_comp_observation_action_le_lawActionBudget hc hc1 hT ht

/-- The squared action envelope is genuinely integrable in time on every
finite preterminal strip.  Fixed-time calibration is now available, but this
is not yet a joint-time transfer of that action to the explicit quotient. -/
theorem integrableOn_lawActionBudget_squared
    {T : ℝ} :
    IntegrableOn (fun _ : ℝ => lawActionBudget ^ 2)
      (Icc 0 T) volume := by
  exact integrableOn_const (measure_Icc_lt_top.ne) (by finiteness)

/-- Its integral is explicit.  This is the finite time budget that M1 may
transfer to the calibrated Borel field; M2 itself makes no such transfer. -/
theorem setIntegral_lawActionBudget_squared
    {T : ℝ} (hT0 : 0 ≤ T) :
    ∫ _ in Icc (0 : ℝ) T, lawActionBudget ^ 2 ∂volume =
      T * lawActionBudget ^ 2 := by
  rw [setIntegral_const]
  simp [MeasureTheory.Measure.real, hT0]

/-- Exact boundary against a common but invalid inference.  A fixed-time
Doob--Dynkin factorization supplies some measurable representative for each
time; it does not identify the explicitly constructed quotient with those
representatives.  The only available relation before M1 is the separately
stated fixed-time existence theorem. -/
theorem fixed_time_factorization_is_not_calibration
    (κ c t : ℝ) :
    ∃ b : Point → Point, StronglyMeasurable b ∧
      conditionalVelocity κ c t = b ∘ observation κ c t :=
  conditionalVelocity_factors_through_observation κ c t

end

end VPSP.JointConditionalVelocityRepresentative

#print axioms
  VPSP.JointConditionalVelocityRepresentative.continuous_preterminalRepresentative
#print axioms
  VPSP.JointConditionalVelocityRepresentative.stronglyMeasurable_preterminalRepresentative
#print axioms
  VPSP.JointConditionalVelocityRepresentative.preterminalRepresentatives_agree_on_overlap
#print axioms
  VPSP.JointConditionalVelocityRepresentative.preterminalRepresentative_comp_observation_ae_eq_conditionalVelocity
#print axioms
  VPSP.JointConditionalVelocityRepresentative.preterminalRepresentative_comp_observation_nested_ae_eq_conditionalVelocity
#print axioms
  VPSP.JointConditionalVelocityRepresentative.lpNorm_preterminalRepresentative_comp_observation_eq_conditionalVelocity
#print axioms
  VPSP.JointConditionalVelocityRepresentative.preterminalRepresentative_comp_observation_action_le_lawActionBudget
#print axioms
  VPSP.JointConditionalVelocityRepresentative.preterminalRepresentative_comp_observation_nested_ae_action_le_lawActionBudget
#print axioms
  VPSP.JointConditionalVelocityRepresentative.integrableOn_lawActionBudget_squared
#print axioms
  VPSP.JointConditionalVelocityRepresentative.setIntegral_lawActionBudget_squared

import Research.NoiseSelectedRectification.CalibratedPosteriorAction

/-!
# A jointly measurable conditional version on a preterminal strip

The implementation of `conditionalVelocity κ c t` is a fixed-time
conditional expectation.  Mathlib correctly identifies each such object only
up to a `sampleMeasure`-null set, and its definition does not provide joint
measurability in `t`.

For the radial Gaussian twist, M1 supplies more information: the explicit
full-branch posterior quotient is calibrated on every physical time slice.
This module records the mathematically appropriate consequence.  Namely, its
pullback along the *joint* observation `(t, Z_t)` is a jointly continuous
version of this family of conditional expectations on every compact
preterminal strip.

This is a genuine version selection: the selected field is strongly
measurable on time--sample space, factors through the joint observation, and
has the literal fixed-time `condExp` as almost-everywhere slices.  It does
*not* claim that the noncanonical Lean functions
`fun p => conditionalVelocity κ c p.1 p.2` themselves are jointly measurable
or product-a.e. equal to the selection; that statement would require an
additional parametrized-conditional-expectation theorem.
-/

namespace VPSP.JointConditionalVelocitySelection

open MeasureTheory Set Topology
open VPSP.LawBasedOUEnergy
open VPSP.JointConditionalVelocityRepresentative
open VPSP.CalibratedPosteriorAction

noncomputable section

/-- The genuine joint observation retaining the time coordinate. -/
def timeObservation (κ c : ℝ) (p : ℝ × Sample) : TimeObservation :=
  (p.1, observation κ c p.1 p.2)

theorem continuous_timeObservation (κ c : ℝ) :
    Continuous (timeObservation κ c) := by
  exact continuous_fst.prodMk (continuous_observationOverTime κ c)

/-- A selected joint conditional version on the compact strip.  It is not a
new posterior formula: it is exactly the already-calibrated clipped
full-branch quotient evaluated at the genuine joint observation. -/
def preterminalJointConditionalVersion (κ c T : ℝ) (p : ℝ × Sample) : Point :=
  preterminalRepresentative κ c T (timeObservation κ c p)

/-- The selected field factors through `(t,Z_t)` pointwise, which is stronger
than merely asserting a separate measurable representative for each time. -/
theorem preterminalJointConditionalVersion_factors_through_timeObservation
    (κ c T : ℝ) :
    preterminalJointConditionalVersion κ c T =
      preterminalRepresentative κ c T ∘ timeObservation κ c := by
  rfl

/-- The selected joint version is exactly the already constructed explicit
sample field.  This pointwise identity is the honest product-space
calibration between the joint version and the posterior formula. -/
theorem preterminalJointConditionalVersion_eq_preterminalSampleVelocity
    (κ c T : ℝ) :
    preterminalJointConditionalVersion κ c T = preterminalSampleVelocity κ c T := by
  rfl

/-- The selected joint conditional version is continuous on all of
time--sample space after clipping, hence is a valid jointly Borel version. -/
theorem continuous_preterminalJointConditionalVersion
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    Continuous (preterminalJointConditionalVersion κ c T) := by
  unfold preterminalJointConditionalVersion
  exact (continuous_preterminalRepresentative hc hT0 hT).comp
    (continuous_timeObservation κ c)

theorem stronglyMeasurable_preterminalJointConditionalVersion
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    StronglyMeasurable (preterminalJointConditionalVersion κ c T) :=
  (continuous_preterminalJointConditionalVersion hc hT0 hT).stronglyMeasurable

/-- The exact definition of a joint conditional version used here.  The
reference time measure is named explicitly, while the conditional-expectation
equality remains a slice assertion, where the raw Mathlib `condExp` is
defined. -/
structure IsPreterminalJointConditionalVersion
    (κ c T : ℝ) (g : ℝ × Sample → Point) : Prop where
  stronglyMeasurable : StronglyMeasurable g
  slice_calibrated :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      (fun ω : Sample => g (t, ω)) =ᵐ[sampleMeasure]
        conditionalVelocity κ c t

/-- M1 plus the explicit Borel quotient supplies a joint conditional version
on every physical compact strip.  This theorem is the valid replacement for
the unavailable claim about joint measurability of the raw time-indexed
`condExp` implementation. -/
theorem explicit_posterior_isPreterminalJointConditionalVersion
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    IsPreterminalJointConditionalVersion κ c T
      (preterminalJointConditionalVersion κ c T) := by
  refine ⟨stronglyMeasurable_preterminalJointConditionalVersion hc hT0 hT, ?_⟩
  exact preterminalRepresentative_comp_observation_nested_ae_eq_conditionalVelocity hc hT

/-- Any two jointly strongly measurable selections having the prescribed
fixed-time conditional-expectation slices agree on the full product measure.
Thus the jointly measurable conditional object is canonical up to the only
equivalence relevant for a spacetime action or continuity equation; no
measurability claim about Mathlib's particular raw `condExp` representatives
is needed for this uniqueness statement. -/
theorem IsPreterminalJointConditionalVersion.ae_eq
    {κ c T : ℝ} {g h : ℝ × Sample → Point}
    (hg : IsPreterminalJointConditionalVersion κ c T g)
    (hh : IsPreterminalJointConditionalVersion κ c T h) :
    g =ᵐ[(volume.restrict (Icc (0 : ℝ) T)).prod sampleMeasure] h := by
  letI : IsFiniteMeasure sampleMeasure := by infer_instance
  apply (Measure.ae_prod_iff_ae_ae
    (hg.stronglyMeasurable.measurableSet_eq_fun hh.stronglyMeasurable)).2
  filter_upwards [hg.slice_calibrated, hh.slice_calibrated] with t hgt hht
  exact hgt.trans hht.symm

/-- In particular, the explicit posterior selection is the unique joint
conditional version modulo the physical `dt × sampleMeasure` null sets. -/
theorem preterminalJointConditionalVersion_ae_eq_of_isPreterminalJointConditionalVersion
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1)
    {g : ℝ × Sample → Point}
    (hg : IsPreterminalJointConditionalVersion κ c T g) :
    preterminalJointConditionalVersion κ c T =ᵐ[
      (volume.restrict (Icc (0 : ℝ) T)).prod sampleMeasure] g :=
  (explicit_posterior_isPreterminalJointConditionalVersion hc hT0 hT).ae_eq hg

/-- Product-a.e. calibration of the *selected* joint conditional version with
the explicit posterior sample field.  It is pointwise because the selection
was made from that field, so no Fubini reversal through an unselected
time-indexed `condExp` is being smuggled in. -/
theorem preterminalJointConditionalVersion_ae_eq_preterminalSampleVelocity
    (κ c T : ℝ) (μ : Measure ℝ) :
    preterminalJointConditionalVersion κ c T =ᵐ[μ.prod sampleMeasure]
      preterminalSampleVelocity κ c T := by
  filter_upwards with p
  rfl

/-- The raw family of fixed-time conditional-expectation implementations.
This definition carries no joint-measurability claim. -/
def rawConditionalVelocityOverTime (κ c : ℝ) (p : ℝ × Sample) : Point :=
  conditionalVelocity κ c p.1 p.2

/-- Exact Lean boundary for upgrading the selected version to a statement
about the raw time-indexed `condExp` implementations.  The nested slice
calibration already exists; `ae_prod_iff_ae_ae` reverses it precisely when
this equality set is measurable.  The current fixed-time `condExp` API does
not supply this premise, so the theorem makes the missing requirement visible
instead of silently assuming a Fubini reversal. -/
theorem preterminalJointConditionalVersion_ae_eq_rawConditionalVelocity_of_measurable_calibrationSet
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1)
    (hmeas : MeasurableSet {p : ℝ × Sample |
      preterminalJointConditionalVersion κ c T p = rawConditionalVelocityOverTime κ c p}) :
    preterminalJointConditionalVersion κ c T =ᵐ[
      (volume.restrict (Icc (0 : ℝ) T)).prod sampleMeasure]
        rawConditionalVelocityOverTime κ c := by
  letI : IsFiniteMeasure sampleMeasure := by infer_instance
  apply (Measure.ae_prod_iff_ae_ae hmeas).2
  exact (explicit_posterior_isPreterminalJointConditionalVersion hc hT0 hT).slice_calibrated

/-- A directly usable corollary of the boundary lemma.  Thus *the only
missing premise* for product-a.e. equality with the raw family is joint
strong measurability of that family itself; the selected version and all
slice-wise calibration work are already available. -/
theorem preterminalJointConditionalVersion_ae_eq_rawConditionalVelocity_of_stronglyMeasurable
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1)
    (hraw : StronglyMeasurable (rawConditionalVelocityOverTime κ c)) :
    preterminalJointConditionalVersion κ c T =ᵐ[
      (volume.restrict (Icc (0 : ℝ) T)).prod sampleMeasure]
        rawConditionalVelocityOverTime κ c := by
  apply preterminalJointConditionalVersion_ae_eq_rawConditionalVelocity_of_measurable_calibrationSet
    hc hT0 hT
  exact (stronglyMeasurable_preterminalJointConditionalVersion hc hT0 hT).measurableSet_eq_fun hraw

/-- The selected version has the already-proved finite quadratic action on a
physical compact strip.  This is a product-measure action statement for the
jointly selected field, not an integral of unrelated fixed-time selections. -/
theorem integrable_preterminalJointConditionalVersion_quadraticAction_prod
    (κ : ℝ) {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    Integrable (fun p : ℝ × Sample =>
      ‖preterminalJointConditionalVersion κ c T p‖ ^ 2)
      ((volume.restrict (Icc 0 T)).prod sampleMeasure) := by
  change Integrable (preterminalSampleQuadraticAction κ c T)
    ((volume.restrict (Icc 0 T)).prod sampleMeasure)
  exact integrable_preterminalSampleQuadraticAction_prod κ hc hc1 hT0 hT

/-- The action identity expressed through the selected joint conditional
version.  Together with the preceding integrability theorem, this is the
usable `dt × sampleMeasure` calibration output of M2. -/
theorem setIntegral_preterminalActionDensity_eq_jointConditionalVersion_action
    (κ : ℝ) {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    ∫ t in Icc 0 T, preterminalActionDensity κ c T t ∂volume =
      ∫ p : ℝ × Sample,
        ‖preterminalJointConditionalVersion κ c T p‖ ^ 2 ∂
          ((volume.restrict (Icc 0 T)).prod sampleMeasure) := by
  simpa only [preterminalJointConditionalVersion_eq_preterminalSampleVelocity,
    preterminalSampleQuadraticAction] using
    setIntegral_preterminalActionDensity_eq_jointIntegral κ hc hc1 hT0 hT

end

end VPSP.JointConditionalVelocitySelection

#print axioms
  VPSP.JointConditionalVelocitySelection.explicit_posterior_isPreterminalJointConditionalVersion
#print axioms
  VPSP.JointConditionalVelocitySelection.IsPreterminalJointConditionalVersion.ae_eq
#print axioms
  VPSP.JointConditionalVelocitySelection.preterminalJointConditionalVersion_ae_eq_of_isPreterminalJointConditionalVersion
#print axioms
  VPSP.JointConditionalVelocitySelection.preterminalJointConditionalVersion_ae_eq_preterminalSampleVelocity
#print axioms
  VPSP.JointConditionalVelocitySelection.preterminalJointConditionalVersion_ae_eq_rawConditionalVelocity_of_measurable_calibrationSet
#print axioms
  VPSP.JointConditionalVelocitySelection.preterminalJointConditionalVersion_ae_eq_rawConditionalVelocity_of_stronglyMeasurable
#print axioms
  VPSP.JointConditionalVelocitySelection.integrable_preterminalJointConditionalVersion_quadraticAction_prod
#print axioms
  VPSP.JointConditionalVelocitySelection.setIntegral_preterminalActionDensity_eq_jointConditionalVersion_action

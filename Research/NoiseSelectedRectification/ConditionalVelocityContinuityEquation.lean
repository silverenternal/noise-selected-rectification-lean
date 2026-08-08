import Research.NoiseSelectedRectification.LawBasedOUEnergy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A noncircular affine weak continuity equation for the OU observation law

At a fixed noise level, the observation is an affine function of time on the
underlying product Gaussian space:

`Z_(c,t) = U_c + t (Y - U_c)`.

The literal conditional velocity in `LawBasedOUEnergy` is a conditional
expectation on that same space.  Consequently, before any posterior-quotient
calibration, one can prove the continuity equation against the full class of
continuous linear test functions (hence a nontrivial `C∞`, globally Lipschitz
test class).  The proof uses only the defining integral identity for
conditional expectation and the explicit affine observation path.

This does not assert the nonlinear distributional continuity equation for
arbitrary `C¹_c` tests.  That upgrade needs a time-space disintegration and
joint measurability/integrability for the conditional field; it must not be
replaced by this affine-test result.
-/

namespace VPSP.ConditionalVelocityContinuityEquation

open MeasureTheory Set
open VPSP.LawBasedOUEnergy

noncomputable section

/-- The continuous linear test functional
`z ↦ a₁ z₁ + a₂ z₂` on the planar observation space.  This is a `C∞`
globally Lipschitz test function. -/
def linearTest (a : Point) : Point →L[ℝ] ℝ :=
  a.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    a.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The observation path is exactly affine in time with velocity the raw
rectification displacement. -/
theorem observation_eq_refreshed_add_smul_displacement
    (κ c t : ℝ) (ω : Sample) :
    observation κ c t ω = refreshedSource c ω + t • displacement κ c ω := by
  ext <;>
    simp [observation, refreshedSource, displacement, targetY,
      VPSP.RadialTwistOUContractedMap.ouInterpolationObservation,
      VPSP.RadialTwistOUContractedMap.ouRefreshedSource, smul_eq_mul] <;>
    ring

theorem observation_integrable (κ c t : ℝ) :
    Integrable (observation κ c t) sampleMeasure := by
  have hsum : Integrable (refreshedSource c + t • displacement κ c) sampleMeasure :=
    ((refreshedSource_memLp_two c).integrable (by norm_num)).add
      (((displacement_memLp_two κ c).integrable (by norm_num)).smul t)
  refine hsum.congr ?_
  filter_upwards with ω
  exact (observation_eq_refreshed_add_smul_displacement κ c t ω).symm

theorem linearTest_integrable_observation (a : Point) (κ c t : ℝ) :
    Integrable (fun ω => linearTest a (observation κ c t ω)) sampleMeasure :=
  (linearTest a).integrable_comp (observation_integrable κ c t)

theorem linearTest_integrable_displacement (a : Point) (κ c : ℝ) :
    Integrable (fun ω => linearTest a (displacement κ c ω)) sampleMeasure :=
  (linearTest a).integrable_comp ((displacement_memLp_two κ c).integrable (by norm_num))

theorem linearTest_integrable_conditionalVelocity (a : Point) (κ c t : ℝ) :
    Integrable (fun ω => linearTest a (conditionalVelocity κ c t ω)) sampleMeasure :=
  (linearTest a).integrable_comp ((conditionalVelocity_memLp_two κ c t).integrable (by norm_num))

/-- Conditioning preserves every linear observable in expectation.  This is
the exact conditional-expectation input for the affine weak equation and does
not mention the explicit posterior quotient. -/
theorem integral_linearTest_conditionalVelocity_eq_displacement
    (a : Point) (κ c t : ℝ) :
    ∫ ω, linearTest a (conditionalVelocity κ c t ω) ∂sampleMeasure =
      ∫ ω, linearTest a (displacement κ c ω) ∂sampleMeasure := by
  calc
    ∫ ω, linearTest a (conditionalVelocity κ c t ω) ∂sampleMeasure =
        linearTest a (∫ ω, conditionalVelocity κ c t ω ∂sampleMeasure) :=
      (linearTest a).integral_comp_comm
        ((conditionalVelocity_memLp_two κ c t).integrable (by norm_num))
    _ = linearTest a (∫ ω, displacement κ c ω ∂sampleMeasure) := by
      congr 1
      change ∫ ω, sampleMeasure[displacement κ c |
        MeasurableSpace.comap (observation κ c t) inferInstance] ω ∂sampleMeasure =
          ∫ ω, displacement κ c ω ∂sampleMeasure
      exact integral_condExp (observationSigma_le κ c t)
    _ = ∫ ω, linearTest a (displacement κ c ω) ∂sampleMeasure :=
      ((linearTest a).integral_comp_comm
        ((displacement_memLp_two κ c).integrable (by norm_num))).symm

/-- Expectation of a linear observable under the observation law. -/
def meanLinearObservation (a : Point) (κ c t : ℝ) : ℝ :=
  ∫ ω, linearTest a (observation κ c t ω) ∂sampleMeasure

/-- Weak velocity pairing, still evaluated on the underlying probability
space. -/
def meanLinearConditionalVelocity (a : Point) (κ c t : ℝ) : ℝ :=
  ∫ ω, linearTest a (conditionalVelocity κ c t ω) ∂sampleMeasure

/-- The raw displacement pairing, which is independent of observation time. -/
def meanLinearDisplacement (a : Point) (κ c : ℝ) : ℝ :=
  ∫ ω, linearTest a (displacement κ c ω) ∂sampleMeasure

theorem meanLinearConditionalVelocity_eq_displacement
    (a : Point) (κ c t : ℝ) :
    meanLinearConditionalVelocity a κ c t = meanLinearDisplacement a κ c :=
  integral_linearTest_conditionalVelocity_eq_displacement a κ c t

/-- The observation law has an affine first-moment evolution for every
continuous linear test. -/
theorem meanLinearObservation_eq_refreshed_add_time_displacement
    (a : Point) (κ c t : ℝ) :
    meanLinearObservation a κ c t =
      ∫ ω, linearTest a (refreshedSource c ω) ∂sampleMeasure +
        t * meanLinearDisplacement a κ c := by
  have hrefresh : Integrable (refreshedSource c) sampleMeasure :=
    (refreshedSource_memLp_two c).integrable (by norm_num)
  have hdisp : Integrable (displacement κ c) sampleMeasure :=
    (displacement_memLp_two κ c).integrable (by norm_num)
  calc
    meanLinearObservation a κ c t =
        linearTest a (∫ ω, observation κ c t ω ∂sampleMeasure) :=
      (linearTest a).integral_comp_comm (observation_integrable κ c t)
    _ = linearTest a (∫ ω, refreshedSource c ω + t • displacement κ c ω ∂sampleMeasure) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with ω
      exact observation_eq_refreshed_add_smul_displacement κ c t ω
    _ = linearTest a
        (∫ ω, refreshedSource c ω ∂sampleMeasure +
          ∫ ω, t • displacement κ c ω ∂sampleMeasure) := by
      congr 1
      change ∫ ω, (refreshedSource c + t • displacement κ c) ω ∂sampleMeasure = _
      exact integral_add hrefresh (hdisp.smul t)
    _ = linearTest a
        (∫ ω, refreshedSource c ω ∂sampleMeasure +
          t • ∫ ω, displacement κ c ω ∂sampleMeasure) := by
      rw [integral_smul]
    _ = ∫ ω, linearTest a (refreshedSource c ω) ∂sampleMeasure +
          t * meanLinearDisplacement a κ c := by
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
        ← (linearTest a).integral_comp_comm hrefresh,
        ← (linearTest a).integral_comp_comm hdisp]
      simp [meanLinearDisplacement, smul_eq_mul]

/-- A noncircular integrated weak continuity equation against every continuous
linear test function.  It is a genuine equation for the OU observation laws:
the right-hand velocity is the literal conditional expectation, not merely an
explicit quotient formula.  Fixed-time quotient calibration is supplied
separately by M1.

The theorem is intentionally limited to linear tests.  Extending it to
arbitrary `C¹_c` tests requires a separate differentiation-under-the-integral
and time-space measurability argument. -/
theorem affine_weak_continuity_equation
    (a : Point) (κ c s t : ℝ) :
    meanLinearObservation a κ c t - meanLinearObservation a κ c s =
      ∫ r in s..t, meanLinearConditionalVelocity a κ c r := by
  rw [meanLinearObservation_eq_refreshed_add_time_displacement,
    meanLinearObservation_eq_refreshed_add_time_displacement]
  have htime : (fun r : ℝ => meanLinearConditionalVelocity a κ c r) =
      fun _ : ℝ => meanLinearDisplacement a κ c := by
    funext r
    exact meanLinearConditionalVelocity_eq_displacement a κ c r
  rw [htime, intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring

/-! ## A bounded `C¹` raw-displacement identity

This is the maximal nonlinear extension available before a time-space
conditional-expectation representative is constructed.  It proves the
fundamental-theorem-of-calculus identity on the actual product Gaussian
coupling and then integrates it over that coupling.  It intentionally does
*not* replace the raw displacement by `conditionalVelocity` inside the time
integral: that requires a jointly measurable conditional-expectation field
and a product-space pull-out/Fubini argument, which remain separate M3/M1
obligations.
-/

/-- A bounded planar `C¹` test with a bounded continuous Fréchet derivative.
The derivative is kept as a continuous linear functional to state the exact
chain-rule pairing with the raw displacement. -/
structure BoundedC1Test where
  toFun : Point → ℝ
  derivative : Point → Point →L[ℝ] ℝ
  continuous_derivative : Continuous derivative
  hasFDerivAt_toFun : ∀ z : Point, HasFDerivAt toFun (derivative z) z
  bounded_toFun : ∃ M : ℝ, ∀ z : Point, ‖toFun z‖ ≤ M
  bounded_derivative : ∃ C : ℝ, ∀ z : Point, ‖derivative z‖ ≤ C

namespace BoundedC1Test

theorem continuous (φ : BoundedC1Test) : Continuous φ.toFun := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (φ.hasFDerivAt_toFun z).continuousAt

theorem continuous_observation_path (κ c : ℝ) (ω : Sample) :
    Continuous (fun r : ℝ => observation κ c r ω) := by
  change Continuous (fun r : ℝ =>
    (1 - r) • (VPSP.RadialTwistOUContractedMap.ouRetainedScale c • ω.1 +
      Real.sqrt c • ω.2) + r • VPSP.GaussianRadialTwistDifferential.affineRadialTwist κ ω.1)
  fun_prop

theorem hasDerivAt_observation_path (κ c : ℝ) (ω : Sample) (r : ℝ) :
    HasDerivAt (fun q : ℝ => observation κ c q ω) (displacement κ c ω) r := by
  have hfst := (hasDerivAt_const r (refreshedSource c ω).1).add
    ((hasDerivAt_id r).mul_const (displacement κ c ω).1)
  have hsnd := (hasDerivAt_const r (refreshedSource c ω).2).add
    ((hasDerivAt_id r).mul_const (displacement κ c ω).2)
  have hderiv := hfst.prodMk hsnd
  rw [show (fun q : ℝ => observation κ c q ω) =
      fun q => ((refreshedSource c ω).1 + q * (displacement κ c ω).1,
        (refreshedSource c ω).2 + q * (displacement κ c ω).2) by
    funext q
    rw [observation_eq_refreshed_add_smul_displacement]
    rfl]
  simpa only [Pi.add_apply, id_eq, zero_add, one_mul, Prod.eta] using hderiv

/-- The chain-rule pairing with the raw rectification displacement. -/
def rawPairing (φ : BoundedC1Test) (κ c r : ℝ) (ω : Sample) : ℝ :=
  φ.derivative (observation κ c r ω) (displacement κ c ω)

/-- The nonlinear test along one literal OU observation path. -/
def pathValue (φ : BoundedC1Test) (κ c : ℝ) (ω : Sample) (r : ℝ) : ℝ :=
  φ.toFun (observation κ c r ω)

theorem pathValue_hasDerivAt (φ : BoundedC1Test) (κ c : ℝ)
    (ω : Sample) (r : ℝ) :
    HasDerivAt (fun q : ℝ => φ.pathValue κ c ω q)
      (φ.rawPairing κ c r ω) r := by
  change HasDerivAt (φ.toFun ∘ fun q : ℝ => observation κ c q ω)
    (φ.rawPairing κ c r ω) r
  simpa only [rawPairing] using
    (φ.hasFDerivAt_toFun (observation κ c r ω)).comp_hasDerivAt r
      (hasDerivAt_observation_path κ c ω r)

theorem continuous_rawPairing (φ : BoundedC1Test) (κ c : ℝ) (ω : Sample) :
    Continuous (fun r : ℝ => φ.rawPairing κ c r ω) := by
  unfold rawPairing
  exact (φ.continuous_derivative.comp
    (continuous_observation_path κ c ω)).clm_apply continuous_const

/-- The literal observation is jointly continuous in time and in the two
Gaussian sample coordinates.  This is the measurable input needed for the
product-space Fubini step; it does not concern the time-indexed conditional
expectation. -/
theorem continuous_observationOverTime (κ c : ℝ) :
    Continuous (fun p : ℝ × Sample => observation κ c p.1 p.2) := by
  change Continuous (fun p : ℝ × Sample =>
    (1 - p.1) • (VPSP.RadialTwistOUContractedMap.ouRetainedScale c • p.2.1 +
      Real.sqrt c • p.2.2) +
      p.1 • VPSP.GaussianRadialTwistDifferential.affineRadialTwist κ p.2.1)
  have hsourceX : Continuous (fun p : ℝ × Sample => p.2.1) := continuous_snd.fst
  have hsourceW : Continuous (fun p : ℝ × Sample => p.2.2) := continuous_snd.snd
  have hrefreshed : Continuous (fun p : ℝ × Sample =>
      VPSP.RadialTwistOUContractedMap.ouRetainedScale c • p.2.1 +
        Real.sqrt c • p.2.2) := by
    exact (hsourceX.const_smul (VPSP.RadialTwistOUContractedMap.ouRetainedScale c : ℝ)).add
      (hsourceW.const_smul (Real.sqrt c : ℝ))
  have htarget : Continuous (fun p : ℝ × Sample =>
      VPSP.GaussianRadialTwistDifferential.affineRadialTwist κ p.2.1) :=
    (VPSP.RadialTwistPositiveNoiseNumerator.continuous_affineRadialTwist κ).comp hsourceX
  have hleft : Continuous (fun p : ℝ × Sample => (1 : ℝ) - p.1) :=
    continuous_const.sub continuous_fst
  have htime : Continuous (fun p : ℝ × Sample => p.1) := continuous_fst
  exact (hleft.smul hrefreshed).add (htime.smul htarget)

/-- The raw displacement is jointly continuous after being pulled back from
the sample factor. -/
theorem continuous_displacementOverTime (κ c : ℝ) :
    Continuous (fun p : ℝ × Sample => displacement κ c p.2) := by
  change Continuous (fun p : ℝ × Sample =>
    VPSP.GaussianRadialTwistDifferential.affineRadialTwist κ p.2.1 -
      (VPSP.RadialTwistOUContractedMap.ouRetainedScale c • p.2.1 +
        Real.sqrt c • p.2.2))
  have hsourceX : Continuous (fun p : ℝ × Sample => p.2.1) := continuous_snd.fst
  have hsourceW : Continuous (fun p : ℝ × Sample => p.2.2) := continuous_snd.snd
  exact ((VPSP.RadialTwistPositiveNoiseNumerator.continuous_affineRadialTwist κ).comp
    hsourceX).sub
      ((hsourceX.const_smul (VPSP.RadialTwistOUContractedMap.ouRetainedScale c : ℝ)).add
        (hsourceW.const_smul (Real.sqrt c : ℝ)))

/-- The nonlinear raw pairing is a jointly continuous real function on
time--sample space. -/
theorem continuous_uncurry_rawPairing (φ : BoundedC1Test) (κ c : ℝ) :
    Continuous (Function.uncurry (fun r ω => φ.rawPairing κ c r ω)) := by
  change Continuous (fun p : ℝ × Sample =>
    φ.derivative (observation κ c p.1 p.2) (displacement κ c p.2))
  exact (φ.continuous_derivative.comp (continuous_observationOverTime κ c)).clm_apply
    (continuous_displacementOverTime κ c)

/-- A bounded derivative controls the raw pairing by a time-independent
integrable displacement envelope.  The time measure is arbitrary but finite,
which isolates the exact Fubini hypothesis used on a compact interval. -/
theorem integrable_uncurry_rawPairing_of_finite_time_measure
    (φ : BoundedC1Test) (κ c : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry (fun r ω => φ.rawPairing κ c r ω))
      (μ.prod sampleMeasure) := by
  letI : IsFiniteMeasure sampleMeasure := by infer_instance
  obtain ⟨C, hC⟩ := φ.bounded_derivative
  have hC_nonneg : 0 ≤ C :=
    (norm_nonneg (φ.derivative (0, 0))).trans (hC (0, 0))
  have hdisplacement : Integrable (displacement κ c) sampleMeasure :=
    (displacement_memLp_two κ c).integrable (by norm_num)
  have henvelope : Integrable (fun p : ℝ × Sample =>
      C * ‖displacement κ c p.2‖) (μ.prod sampleMeasure) := by
    simpa only using (hdisplacement.comp_snd μ).norm.const_mul C
  refine henvelope.mono (φ.continuous_uncurry_rawPairing κ c).stronglyMeasurable.aestronglyMeasurable ?_
  filter_upwards with p
  calc
    ‖Function.uncurry (fun r ω => φ.rawPairing κ c r ω) p‖ =
        ‖φ.derivative (observation κ c p.1 p.2) (displacement κ c p.2)‖ := by
      rfl
    _ ≤ ‖φ.derivative (observation κ c p.1 p.2)‖ * ‖displacement κ c p.2‖ :=
      (φ.derivative (observation κ c p.1 p.2)).le_opNorm _
    _ ≤ C * ‖displacement κ c p.2‖ :=
      mul_le_mul_of_nonneg_right (hC (observation κ c p.1 p.2)) (norm_nonneg _)
    _ ≤ ‖C * ‖displacement κ c p.2‖‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC_nonneg (norm_nonneg _))]

/-- The raw pairing is integrable on the exact product reference measure
used by the interval Fubini theorem. -/
theorem integrable_uncurry_rawPairing_on_interval
    (φ : BoundedC1Test) (κ c s t : ℝ) :
    Integrable (Function.uncurry (fun r ω => φ.rawPairing κ c r ω))
      ((volume.restrict (uIoc s t)).prod sampleMeasure) := by
  rcases le_total s t with hst | hts
  · rw [uIoc_of_le hst]
    exact φ.integrable_uncurry_rawPairing_of_finite_time_measure κ c
      (volume.restrict (Ioc s t))
  · rw [uIoc_of_ge hts]
    exact φ.integrable_uncurry_rawPairing_of_finite_time_measure κ c
      (volume.restrict (Ioc t s))

/-- The legitimate time--sample Fubini interchange for the raw nonlinear
pairing.  Its sole analytic input is the compact-interval product
integrability above; no conditional expectation appears. -/
theorem rawPairing_intervalIntegral_integral_swap
    (φ : BoundedC1Test) (κ c s t : ℝ) :
    (∫ r in s..t, ∫ ω, φ.rawPairing κ c r ω ∂sampleMeasure) =
      ∫ ω, (∫ r in s..t, φ.rawPairing κ c r ω) ∂sampleMeasure := by
  letI : IsFiniteMeasure sampleMeasure := by infer_instance
  exact intervalIntegral_integral_swap (φ.integrable_uncurry_rawPairing_on_interval κ c s t)

/-- Fundamental theorem of calculus along every actual affine observation
path.  No posterior quotient or selected inverse branch occurs here. -/
theorem pathValue_increment_eq_intervalIntegral_rawPairing
    (φ : BoundedC1Test) (κ c s t : ℝ) (ω : Sample) :
    φ.pathValue κ c ω t - φ.pathValue κ c ω s =
      ∫ r in s..t, φ.rawPairing κ c r ω := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => φ.pathValue_hasDerivAt κ c ω r)
    ((φ.continuous_rawPairing κ c ω).intervalIntegrable s t)

theorem integrable_pathValue
    (φ : BoundedC1Test) (κ c r : ℝ) :
    Integrable (fun ω => φ.pathValue κ c ω r) sampleMeasure := by
  obtain ⟨M, hM⟩ := φ.bounded_toFun
  have hM_nonneg : 0 ≤ M := (norm_nonneg (φ.toFun (0, 0))).trans (hM (0, 0))
  refine (integrable_const M).mono ?_ ?_
  · have hstrong : StronglyMeasurable (φ.toFun ∘ observation κ c r) :=
      (φ.continuous.comp (continuous_observation κ c r)).stronglyMeasurable
    exact hstrong.aestronglyMeasurable
  · filter_upwards with ω
    calc
      ‖φ.pathValue κ c ω r‖ ≤ M := by
        simpa only [pathValue] using hM (observation κ c r ω)
      _ ≤ ‖M‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hM_nonneg]

/-- Integrated nonlinear raw-displacement transport identity.  This is a
rigorous law-level statement because the bounded test makes both endpoint
observables integrable.  The right side is deliberately an iterated integral
along the same sample path; exchanging its two integrations is not claimed. -/
theorem boundedC1_raw_displacement_identity
    (φ : BoundedC1Test) (κ c s t : ℝ) :
    (∫ ω, φ.toFun (observation κ c t ω) ∂sampleMeasure) -
      ∫ ω, φ.toFun (observation κ c s ω) ∂sampleMeasure =
      ∫ ω, (∫ r in s..t, φ.rawPairing κ c r ω) ∂sampleMeasure := by
  calc
    (∫ ω, φ.toFun (observation κ c t ω) ∂sampleMeasure) -
        ∫ ω, φ.toFun (observation κ c s ω) ∂sampleMeasure =
        ∫ ω, (φ.pathValue κ c ω t - φ.pathValue κ c ω s) ∂sampleMeasure := by
      symm
      exact integral_sub (φ.integrable_pathValue κ c t)
        (φ.integrable_pathValue κ c s)
    _ = ∫ ω, (∫ r in s..t, φ.rawPairing κ c r ω) ∂sampleMeasure := by
      apply integral_congr_ae
      filter_upwards with ω
      exact φ.pathValue_increment_eq_intervalIntegral_rawPairing κ c s t ω

/-- The bounded-C¹ raw identity with its time and sample integrations
interchanged.  This is the full nonlinear raw-displacement continuity
identity; the still-open next step is only the replacement of the raw
displacement by a jointly selected conditional velocity. -/
theorem boundedC1_raw_displacement_identity_swapped
    (φ : BoundedC1Test) (κ c s t : ℝ) :
    (∫ ω, φ.toFun (observation κ c t ω) ∂sampleMeasure) -
      ∫ ω, φ.toFun (observation κ c s ω) ∂sampleMeasure =
      ∫ r in s..t, ∫ ω, φ.rawPairing κ c r ω ∂sampleMeasure := by
  rw [φ.boundedC1_raw_displacement_identity κ c s t]
  exact (φ.rawPairing_intervalIntegral_integral_swap κ c s t).symm

end BoundedC1Test

end

end VPSP.ConditionalVelocityContinuityEquation

#print axioms
  VPSP.ConditionalVelocityContinuityEquation.integral_linearTest_conditionalVelocity_eq_displacement
#print axioms VPSP.ConditionalVelocityContinuityEquation.affine_weak_continuity_equation
#print axioms
  VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test.boundedC1_raw_displacement_identity
#print axioms
  VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test.integrable_uncurry_rawPairing_on_interval
#print axioms
  VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test.rawPairing_intervalIntegral_integral_swap
#print axioms
  VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test.boundedC1_raw_displacement_identity_swapped

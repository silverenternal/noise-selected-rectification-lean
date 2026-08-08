import Research.NoiseSelectedRectification.HermiteBoundaryLayerAsymptotic

/-!
# Moving-boundary Hermite crossover kernel

This file isolates the analytic core of the coupled high-frequency/small-noise
limit.  The cutoff is allowed to move through a radius sequence `r n -> 1`.
The only geometric side condition is the genuine refresh condition
`0 < r n <= 1` eventually; convergence of the integral is not assumed.
-/

namespace VPSP.HermiteCrossoverKernel

open Filter MeasureTheory Set
open VPSP.HermiteBoundaryLayerAsymptotic

noncomputable def movingUpper (lambda : ℝ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt lambda / r n

noncomputable def movingCrossoverKernel
    (lambda : ℝ) (r : ℕ → ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  if v ∈ Set.Icc (0 : ℝ) (movingUpper lambda r n) then
    rawScaledStudentKernel n v
  else 0

noncomputable def crossoverGaussianKernel (lambda : ℝ) (v : ℝ) : ℝ :=
  if v ∈ Set.Icc (0 : ℝ) (Real.sqrt lambda) then Real.exp (-v ^ 2) else 0

/-- Canonical annealing schedule with `(n+1) c_n = lambda`.  Initial indices
for which `c_n >= 1` are harmless: all crossover statements are asymptotic. -/
noncomputable def canonicalRadius (lambda : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (1 - lambda / ((n + 1 : ℕ) : ℝ))

theorem tendsto_lambda_div_nat (lambda : ℝ) :
    Tendsto (fun n : ℕ => lambda / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
  have hden : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  simpa using tendsto_const_nhds.div_atTop hden

theorem tendsto_canonicalRadius (lambda : ℝ) :
    Tendsto (canonicalRadius lambda) atTop (nhds 1) := by
  have hbase : Tendsto (fun n : ℕ => 1 - lambda / ((n + 1 : ℕ) : ℝ))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_lambda_div_nat lambda)
  change Tendsto (fun n : ℕ =>
    Real.sqrt (1 - lambda / ((n + 1 : ℕ) : ℝ))) atTop (nhds 1)
  simpa using hbase.sqrt

theorem canonicalRadius_eventually_refresh_range {lambda : ℝ}
    (hlambda : 0 < lambda) :
    ∀ᶠ n in atTop, 0 < canonicalRadius lambda n ∧ canonicalRadius lambda n ≤ 1 := by
  have hsmall : ∀ᶠ n in atTop, lambda / ((n + 1 : ℕ) : ℝ) < 1 :=
    (tendsto_lambda_div_nat lambda).eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [hsmall] with n hn
  have hquot_nonneg : 0 ≤ lambda / ((n + 1 : ℕ) : ℝ) := by positivity
  constructor
  · show 0 < Real.sqrt (1 - lambda / ((n + 1 : ℕ) : ℝ))
    exact Real.sqrt_pos.2 (by linarith)
  · show Real.sqrt (1 - lambda / ((n + 1 : ℕ) : ℝ)) ≤ 1
    rw [Real.sqrt_le_one]
    linarith

theorem canonical_correlationSine_eq {lambda : ℝ}
    (n : ℕ) (hsmall : lambda / ((n + 1 : ℕ) : ℝ) < 1) :
    VPSP.HermiteFiniteNoiseBoundaryLayer.correlationSine
        (canonicalRadius lambda n) =
      Real.sqrt (lambda / ((n + 1 : ℕ) : ℝ)) := by
  have hrad : 0 ≤ 1 - lambda / ((n + 1 : ℕ) : ℝ) := by linarith
  have hrsq : canonicalRadius lambda n ^ 2 =
      1 - lambda / ((n + 1 : ℕ) : ℝ) := by
    unfold canonicalRadius
    exact Real.sq_sqrt hrad
  unfold VPSP.HermiteFiniteNoiseBoundaryLayer.correlationSine
  congr 1
  rw [hrsq]
  ring

theorem canonical_correlationSine_mul_sqrt {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (n : ℕ) (hsmall : lambda / ((n + 1 : ℕ) : ℝ) < 1) :
    VPSP.HermiteFiniteNoiseBoundaryLayer.correlationSine
        (canonicalRadius lambda n) *
        Real.sqrt ((n + 1 : ℕ) : ℝ) = Real.sqrt lambda := by
  rw [canonical_correlationSine_eq n hsmall,
    Real.sqrt_div hlambda ((n + 1 : ℕ) : ℝ)]
  have hsqrt_ne : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_movingUpper {lambda : ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (nhds 1)) :
    Tendsto (movingUpper lambda r) atTop (nhds (Real.sqrt lambda)) := by
  have hconst : Tendsto (fun _ : ℕ => Real.sqrt lambda) atTop
      (nhds (Real.sqrt lambda)) := tendsto_const_nhds
  have h := hconst.div hr (by norm_num : (1 : ℝ) ≠ 0)
  change Tendsto (fun n => Real.sqrt lambda / r n) atTop
    (nhds (Real.sqrt lambda))
  have heq : ((fun _ : ℕ => Real.sqrt lambda) / r) =ᶠ[atTop]
      (fun n => Real.sqrt lambda / r n) :=
    Filter.Eventually.of_forall (fun _ => rfl)
  simpa only [div_one] using h.congr' heq

theorem tendsto_movingCrossoverKernel {lambda v : ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (nhds 1))
    (hrange : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ 1) :
    Tendsto (fun n => movingCrossoverKernel lambda r n v) atTop
      (nhds (crossoverGaussianKernel lambda v)) := by
  have hsqrt : 0 ≤ Real.sqrt lambda := Real.sqrt_nonneg lambda
  rcases lt_or_ge v 0 with hv | hv
  · have hzero : ∀ n, movingCrossoverKernel lambda r n v = 0 := by
      intro n
      simp [movingCrossoverKernel, not_le_of_gt hv]
    simpa [crossoverGaussianKernel, not_le_of_gt hv, hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  · rcases le_or_gt v (Real.sqrt lambda) with hvupper | hvupper
    · have hmem : ∀ᶠ n in atTop,
          v ∈ Set.Icc (0 : ℝ) (movingUpper lambda r n) := by
        filter_upwards [hrange] with n hn
        refine ⟨hv, hvupper.trans ?_⟩
        rw [movingUpper, le_div_iff₀ hn.1]
        exact mul_le_of_le_one_right hsqrt hn.2
      have heq : ∀ᶠ n in atTop,
          movingCrossoverKernel lambda r n v = rawScaledStudentKernel n v := by
        filter_upwards [hmem] with n hn
        simp [movingCrossoverKernel, hn]
      have hraw : Tendsto (fun n => rawScaledStudentKernel n v) atTop
          (nhds (Real.exp (-v ^ 2))) := by
        exact tendsto_untruncated_scaledStudentKernel v
      simpa [crossoverGaussianKernel, hv, hvupper] using
        hraw.congr' (Filter.EventuallyEq.symm heq)
    · have heventually : ∀ᶠ n in atTop, movingUpper lambda r n < v :=
        (tendsto_movingUpper hr).eventually (eventually_lt_nhds hvupper)
      have hzero : ∀ᶠ n in atTop,
          movingCrossoverKernel lambda r n v = 0 := by
        filter_upwards [heventually] with n hn
        simp [movingCrossoverKernel, not_le_of_gt hn]
      simpa [crossoverGaussianKernel, not_le_of_gt hvupper] using
        (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hzero) :
          Tendsto (fun n => movingCrossoverKernel lambda r n v) atTop (nhds 0))

theorem movingCrossoverKernel_measurable
    (lambda : ℝ) (r : ℕ → ℝ) (n : ℕ) :
    Measurable (movingCrossoverKernel lambda r n) := by
  unfold movingCrossoverKernel rawScaledStudentKernel
  apply Measurable.ite measurableSet_Icc <;> fun_prop

theorem crossoverGaussianKernel_measurable (lambda : ℝ) :
    Measurable (crossoverGaussianKernel lambda) := by
  unfold crossoverGaussianKernel
  apply Measurable.ite measurableSet_Icc <;> fun_prop

theorem norm_movingCrossoverKernel_le_cauchy
    (lambda : ℝ) (r : ℕ → ℝ) (n : ℕ) (v : ℝ) :
    ‖movingCrossoverKernel lambda r n v‖ ≤ (1 + v ^ 2)⁻¹ := by
  by_cases hmem : v ∈ Set.Icc (0 : ℝ) (movingUpper lambda r n)
  · rw [movingCrossoverKernel, if_pos hmem]
    exact norm_rawScaledStudentKernel_le_cauchy n v
  · rw [movingCrossoverKernel, if_neg hmem, norm_zero]
    positivity

theorem integral_crossoverGaussianKernel (lambda : ℝ) :
    (∫ v : ℝ, crossoverGaussianKernel lambda v) =
      ∫ v in (0 : ℝ)..Real.sqrt lambda, Real.exp (-v ^ 2) := by
  have hfun : crossoverGaussianKernel lambda =
      (Set.Icc (0 : ℝ) (Real.sqrt lambda)).indicator
        (fun v : ℝ => Real.exp (-v ^ 2)) := by
    funext v
    simp [crossoverGaussianKernel, Set.indicator]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc,
    intervalIntegral.integral_of_le (Real.sqrt_nonneg lambda),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Dominated convergence for the moving cutoff.  This is the analytic core
of the `k c -> lambda` crossover and does not assume its conclusion. -/
theorem tendsto_integral_movingCrossoverKernel
    {lambda : ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (nhds 1))
    (hrange : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ 1) :
    Tendsto (fun n => ∫ v : ℝ, movingCrossoverKernel lambda r n v) atTop
      (nhds (∫ v in (0 : ℝ)..Real.sqrt lambda, Real.exp (-v ^ 2))) := by
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun v : ℝ => (1 + v ^ 2)⁻¹)
    (fun n => (movingCrossoverKernel_measurable lambda r n).aestronglyMeasurable)
    integrable_inv_one_add_sq
    (fun n => Filter.Eventually.of_forall
      (norm_movingCrossoverKernel_le_cauchy lambda r n))
    (Filter.Eventually.of_forall
      (fun v => tendsto_movingCrossoverKernel hr hrange))
  simpa [integral_crossoverGaussianKernel lambda] using hdom

/-- The canonical schedule already realizes the moving-boundary crossover at
the kernel-integral level.  No limit statement is included among the
hypotheses. -/
theorem tendsto_integral_canonicalCrossoverKernel {lambda : ℝ}
    (hlambda : 0 < lambda) :
    Tendsto
      (fun n => ∫ v : ℝ,
        movingCrossoverKernel lambda (canonicalRadius lambda) n v)
      atTop
      (nhds (∫ v in (0 : ℝ)..Real.sqrt lambda, Real.exp (-v ^ 2))) := by
  exact tendsto_integral_movingCrossoverKernel
    (tendsto_canonicalRadius lambda)
    (canonicalRadius_eventually_refresh_range hlambda)

theorem integral_canonicalCrossoverKernel_eq {lambda : ℝ}
    (hlambda : 0 < lambda) (n : ℕ)
    (hsmall : lambda / ((n + 1 : ℕ) : ℝ) < 1) :
    (∫ v : ℝ, movingCrossoverKernel lambda (canonicalRadius lambda) n v) =
      Real.sqrt ((n + 1 : ℕ) : ℝ) *
        studentIntegralAt
          (VPSP.HermiteFiniteNoiseBoundaryLayer.correlationSine
              (canonicalRadius lambda n) / canonicalRadius lambda n)
          (n + 1) := by
  let radius := canonicalRadius lambda n
  let sine := VPSP.HermiteFiniteNoiseBoundaryLayer.correlationSine radius
  have hradius : 0 < radius := by
    dsimp [radius, canonicalRadius]
    exact Real.sqrt_pos.2 (by linarith)
  have hsine : 0 ≤ sine := by
    dsimp [sine, VPSP.HermiteFiniteNoiseBoundaryLayer.correlationSine]
    positivity
  have hscale : sine * Real.sqrt ((n + 1 : ℕ) : ℝ) = Real.sqrt lambda := by
    simpa [radius, sine] using
      canonical_correlationSine_mul_sqrt hlambda.le n hsmall
  have hcutoff : Real.sqrt ((n + 1 : ℕ) : ℝ) * (sine / radius) =
      movingUpper lambda (canonicalRadius lambda) n := by
    unfold movingUpper
    dsimp [radius] at hscale ⊢
    calc
      Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (VPSP.HermiteFiniteNoiseBoundaryLayer.correlationSine
            (canonicalRadius lambda n) / canonicalRadius lambda n) =
        (VPSP.HermiteFiniteNoiseBoundaryLayer.correlationSine
            (canonicalRadius lambda n) *
          Real.sqrt ((n + 1 : ℕ) : ℝ)) / canonicalRadius lambda n := by ring
      _ = Real.sqrt lambda / canonicalRadius lambda n := by rw [hscale]
  have hfun : movingCrossoverKernel lambda (canonicalRadius lambda) n =
      scaledStudentKernel (sine / radius) n := by
    funext v
    simp only [movingCrossoverKernel, scaledStudentKernel]
    rw [hcutoff]
  rw [hfun, integral_scaledStudentKernel_eq n (div_nonneg hsine hradius.le)]

/-- Exact bridge from the canonical moving kernel to the original odd-chaos
multiplier. -/
theorem canonical_oddBandMultiplier_eq {lambda : ℝ}
    (hlambda : 0 < lambda) (n : ℕ)
    (hsmall : lambda / ((n + 1 : ℕ) : ℝ) < 1) :
    VPSP.HermiteFiniteNoiseOrdering.oddBandMultiplier
        (canonicalRadius lambda n) (n + 1) =
      (canonicalRadius lambda n / Real.sqrt lambda) *
        (∫ v : ℝ, movingCrossoverKernel lambda (canonicalRadius lambda) n v) := by
  let radius := canonicalRadius lambda n
  let sine := VPSP.HermiteFiniteNoiseBoundaryLayer.correlationSine radius
  let student := studentIntegralAt (sine / radius) (n + 1)
  have hradius : 0 < radius := by
    dsimp [radius, canonicalRadius]
    exact Real.sqrt_pos.2 (by linarith)
  have hradius_one : radius < 1 := by
    have hquot_pos : 0 < lambda / ((n + 1 : ℕ) : ℝ) := by positivity
    have hrad : 0 ≤ 1 - lambda / ((n + 1 : ℕ) : ℝ) := by linarith
    dsimp [radius, canonicalRadius]
    calc
      Real.sqrt (1 - lambda / ((n + 1 : ℕ) : ℝ)) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt hrad (by linarith)
      _ = 1 := Real.sqrt_one
  have hsine : 0 < sine := by
    exact VPSP.HermiteFiniteNoiseBoundaryLayer.correlationSine_pos
      hradius hradius_one
  have hscale : sine * Real.sqrt ((n + 1 : ℕ) : ℝ) = Real.sqrt lambda := by
    simpa [radius, sine] using
      canonical_correlationSine_mul_sqrt hlambda.le n hsmall
  have hintegral :
      (∫ v : ℝ, movingCrossoverKernel lambda (canonicalRadius lambda) n v) =
        Real.sqrt ((n + 1 : ℕ) : ℝ) * student := by
    simpa [radius, sine, student] using
      integral_canonicalCrossoverKernel_eq hlambda n hsmall
  rw [VPSP.HermiteFiniteNoiseBoundaryLayer.oddBandMultiplier_eq_truncatedStudent
    (n + 1) hradius hradius_one]
  unfold VPSP.HermiteFiniteNoiseBoundaryLayer.truncatedStudentIntegral
  change radius / sine * student =
    radius / Real.sqrt lambda *
      (∫ v : ℝ, movingCrossoverKernel lambda (canonicalRadius lambda) n v)
  rw [hintegral]
  have hsine_ne : sine ≠ 0 := ne_of_gt hsine
  have hsqrtN_ne : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← hscale]
  field_simp [hsine_ne, hsqrtN_ne]

noncomputable def crossoverProfile (lambda : ℝ) : ℝ :=
  (1 / Real.sqrt lambda) *
    ∫ v in (0 : ℝ)..Real.sqrt lambda, Real.exp (-v ^ 2)

theorem crossoverProfile_eq_unit_interval {lambda : ℝ} (hlambda : 0 < lambda) :
    crossoverProfile lambda =
      ∫ y in (0 : ℝ)..1, Real.exp (-lambda * y ^ 2) := by
  let root := Real.sqrt lambda
  have hroot : 0 < root := by
    dsimp [root]
    exact Real.sqrt_pos.2 hlambda
  have hscale :
      (∫ v in (0 : ℝ)..root, Real.exp (-v ^ 2)) =
        root * ∫ y in (0 : ℝ)..1, Real.exp (-(y * root) ^ 2) := by
    simpa using
      (intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ))
        (b := (1 : ℝ)) (f := fun v : ℝ => Real.exp (-v ^ 2)) root).symm
  unfold crossoverProfile
  change (1 / root) * (∫ v in (0 : ℝ)..root, Real.exp (-v ^ 2)) = _
  rw [hscale]
  have hcancel : (1 / root) * root = 1 := by field_simp
  rw [← mul_assoc, hcancel, one_mul]
  apply intervalIntegral.integral_congr
  intro y _
  change Real.exp (-(y * root) ^ 2) = Real.exp (-lambda * y ^ 2)
  have hroot_sq : root ^ 2 = lambda := by
    dsimp [root]
    exact Real.sq_sqrt hlambda.le
  rw [mul_pow, hroot_sq]
  ring_nf

theorem continuous_crossoverAverage :
    Continuous (fun lambda : ℝ =>
      ∫ y in (0 : ℝ)..1, Real.exp (-lambda * y ^ 2)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

/-- The canonical crossover recovers the identity/no-noise regime as
`lambda` decreases to zero from the physically meaningful side. -/
theorem tendsto_crossoverProfile_zero :
    Tendsto crossoverProfile (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
  let average : ℝ → ℝ := fun lambda =>
    ∫ y in (0 : ℝ)..1, Real.exp (-lambda * y ^ 2)
  have havg : Tendsto average (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (average 0)) :=
    continuous_crossoverAverage.continuousAt.tendsto.mono_left inf_le_left
  have heq : crossoverProfile =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] average := by
    filter_upwards [self_mem_nhdsWithin] with lambda hlambda
    exact crossoverProfile_eq_unit_interval hlambda
  have hlim := havg.congr' (Filter.EventuallyEq.symm heq)
  simpa [average] using hlim

/-- The opposite edge of the crossover recovers the fixed-refresh
half-Gaussian boundary layer. -/
theorem tendsto_sqrt_mul_crossoverProfile_atTop :
    Tendsto (fun lambda : ℝ => Real.sqrt lambda * crossoverProfile lambda)
      atTop (nhds (Real.sqrt Real.pi / 2)) := by
  have hgauss : IntegrableOn (fun v : ℝ => Real.exp (-v ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one).integrableOn
  have hupper : Tendsto (fun lambda : ℝ => Real.sqrt lambda) atTop atTop :=
    Real.tendsto_sqrt_atTop
  have hintegral := intervalIntegral_tendsto_integral_Ioi
    (f := fun v : ℝ => Real.exp (-v ^ 2)) (b := fun lambda : ℝ => Real.sqrt lambda)
    0 hgauss hupper
  have hgaussian_value :
      (∫ v in Set.Ioi (0 : ℝ), Real.exp (-v ^ 2)) =
        Real.sqrt Real.pi / 2 := by
    simpa using (integral_gaussian_Ioi (1 : ℝ))
  rw [hgaussian_value] at hintegral
  apply hintegral.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lambda hlambda
  unfold crossoverProfile
  have hroot : Real.sqrt lambda ≠ 0 := Real.sqrt_ne_zero'.2 hlambda
  field_simp

/-- Canonical `k c -> lambda` crossover for the exact candidate finite-refresh
odd-chaos multiplier. -/
theorem tendsto_canonical_oddBandMultiplier {lambda : ℝ}
    (hlambda : 0 < lambda) :
    Tendsto
      (fun n => VPSP.HermiteFiniteNoiseOrdering.oddBandMultiplier
        (canonicalRadius lambda n) (n + 1))
      atTop (nhds (crossoverProfile lambda)) := by
  have hprefactor : Tendsto
      (fun n => canonicalRadius lambda n / Real.sqrt lambda) atTop
      (nhds (1 / Real.sqrt lambda)) := by
    exact (tendsto_canonicalRadius lambda).div_const (Real.sqrt lambda)
  have hintegral := tendsto_integral_canonicalCrossoverKernel hlambda
  have hproduct := hprefactor.mul hintegral
  have hsmall : ∀ᶠ n in atTop, lambda / ((n + 1 : ℕ) : ℝ) < 1 :=
    (tendsto_lambda_div_nat lambda).eventually (eventually_lt_nhds zero_lt_one)
  unfold crossoverProfile
  apply hproduct.congr'
  filter_upwards [hsmall] with n hn
  exact (canonical_oddBandMultiplier_eq hlambda n hn).symm

end VPSP.HermiteCrossoverKernel

#print axioms VPSP.HermiteCrossoverKernel.tendsto_movingUpper
#print axioms VPSP.HermiteCrossoverKernel.tendsto_lambda_div_nat
#print axioms VPSP.HermiteCrossoverKernel.tendsto_canonicalRadius
#print axioms VPSP.HermiteCrossoverKernel.canonicalRadius_eventually_refresh_range
#print axioms VPSP.HermiteCrossoverKernel.canonical_correlationSine_eq
#print axioms VPSP.HermiteCrossoverKernel.canonical_correlationSine_mul_sqrt
#print axioms VPSP.HermiteCrossoverKernel.tendsto_movingCrossoverKernel
#print axioms VPSP.HermiteCrossoverKernel.movingCrossoverKernel_measurable
#print axioms VPSP.HermiteCrossoverKernel.crossoverGaussianKernel_measurable
#print axioms VPSP.HermiteCrossoverKernel.norm_movingCrossoverKernel_le_cauchy
#print axioms VPSP.HermiteCrossoverKernel.integral_crossoverGaussianKernel
#print axioms VPSP.HermiteCrossoverKernel.tendsto_integral_movingCrossoverKernel
#print axioms VPSP.HermiteCrossoverKernel.tendsto_integral_canonicalCrossoverKernel
#print axioms VPSP.HermiteCrossoverKernel.integral_canonicalCrossoverKernel_eq
#print axioms VPSP.HermiteCrossoverKernel.canonical_oddBandMultiplier_eq
#print axioms VPSP.HermiteCrossoverKernel.crossoverProfile_eq_unit_interval
#print axioms VPSP.HermiteCrossoverKernel.continuous_crossoverAverage
#print axioms VPSP.HermiteCrossoverKernel.tendsto_crossoverProfile_zero
#print axioms VPSP.HermiteCrossoverKernel.tendsto_sqrt_mul_crossoverProfile_atTop
#print axioms VPSP.HermiteCrossoverKernel.tendsto_canonical_oddBandMultiplier

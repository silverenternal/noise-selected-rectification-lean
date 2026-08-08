import Research.NoiseSelectedRectification.RadialTwistPosteriorVelocityCompactCylinder

/-!
# Growth reduction for the actual posterior velocity

Global continuation cannot be inferred from compact-cylinder bounds.  The
actual velocity growth is controlled by a posterior conditional first moment,
and this file derives that reduction from the full source integrals.

The contracted radial-twist map currently has a global upper growth bound but
only core-local lower-Lipschitz estimates.  Consequently no global linear
bound for the conditional first moment is asserted here.  This isolates the
precise analytic gate needed for preterminal continuation without discarding
the outside branch or assuming a global denominator floor.
-/

namespace VPSP.RadialTwistPosteriorVelocityGrowth

open MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.PosteriorMultibranchQuotient
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus

noncomputable section

/-- Unnormalized first source moment under the exact posterior likelihood. -/
def posteriorSourceFirstMoment (κ c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ x, ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
    (ouContractedInterpolation κ c t x) z ∂standardGaussianMeasure

/-- The genuine conditional first product-norm moment. -/
def posteriorConditionalFirstMoment (κ c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  posteriorSourceFirstMoment κ c t z /
    posteriorDenominatorReal κ c t z

theorem posteriorSourceFirstMoment_integrable
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ =>
      ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) z) standardGaussianMeasure := by
  let v := ouPosteriorVariance c t
  let P := (2 * Real.pi * v)⁻¹
  have hv : 0 < v := ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P :=
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have hnorm : Integrable (fun x : ℝ × ℝ => ‖x‖)
      standardGaussianMeasure :=
    (position_memLp_two.integrable (by norm_num)).norm
  have hmajorant : Integrable (fun x : ℝ × ℝ => P * ‖x‖)
      standardGaussianMeasure := hnorm.const_mul P
  apply hmajorant.mono'
  · have hkernel : Continuous (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal v
          (ouContractedInterpolation κ c t x) z) := by
      have hbase : Continuous (fun m : ℝ × ℝ =>
          additiveGaussianKernelReal v m z) := by
        unfold additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hbase.comp (continuous_ouContractedInterpolation κ c t)
    exact (continuous_norm.mul hkernel).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      have hk0 := additiveGaussianKernelReal_nonneg hv
        (ouContractedInterpolation κ c t x) z
      have hkP := additiveGaussianKernelReal_le_prefactor hv
        (ouContractedInterpolation κ c t x) z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hk0)]
      simpa [P, mul_comm] using
        mul_le_mul_of_nonneg_left hkP (norm_nonneg x)

theorem posteriorSourceFirstMoment_nonneg
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    0 ≤ posteriorSourceFirstMoment κ c t z := by
  unfold posteriorSourceFirstMoment
  exact integral_nonneg fun x => mul_nonneg (norm_nonneg _)
    (additiveGaussianKernelReal_nonneg
      (ouPosteriorVariance_pos hc ht) _ _)

theorem posteriorConditionalFirstMoment_nonneg
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    0 ≤ posteriorConditionalFirstMoment κ c t z := by
  unfold posteriorConditionalFirstMoment
  exact div_nonneg (posteriorSourceFirstMoment_nonneg hc ht z)
    (posteriorDenominatorReal_pos hc ht z).le

/-- Pointwise full-integrand estimate retaining the exact likelihood rather
than replacing it by its Gaussian prefactor. -/
theorem posteriorNumeratorIntegrand_norm_le_likelihood
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1)
    (z x : ℝ × ℝ) :
    ‖posteriorNumeratorIntegrand κ c t z x‖ ≤
      |(1 - t)⁻¹| * (2 * ‖x‖ + ‖z‖) *
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z := by
  let K := additiveGaussianKernelReal (ouPosteriorVariance c t)
    (ouContractedInterpolation κ c t x) z
  have hv := ouPosteriorVariance_pos hc ht
  have hK : 0 ≤ K := additiveGaussianKernelReal_nonneg hv _ _
  have htwist := norm_affineRadialTwist_le_two κ x
  have hdisplacement : ‖affineRadialTwist κ x - z‖ ≤ 2 * ‖x‖ + ‖z‖ :=
    (norm_sub_le _ _).trans (add_le_add htwist le_rfl)
  unfold posteriorNumeratorIntegrand
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hK]
  change K * (|(1 - t)⁻¹| * ‖affineRadialTwist κ x - z‖) ≤
    |(1 - t)⁻¹| * (2 * ‖x‖ + ‖z‖) * K
  calc
    K * (|(1 - t)⁻¹| * ‖affineRadialTwist κ x - z‖) ≤
        K * (|(1 - t)⁻¹| * (2 * ‖x‖ + ‖z‖)) := by
      gcongr
    _ = |(1 - t)⁻¹| * (2 * ‖x‖ + ‖z‖) * K := by ring

/-- The full numerator is bounded by the exact likelihood-weighted first
moment and mass.  Both core and outside contributions remain inside the full
source integral. -/
theorem norm_posteriorNumerator_le_conditional_components
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    ‖posteriorNumerator κ c t z‖ ≤
      |(1 - t)⁻¹| *
        (2 * posteriorSourceFirstMoment κ c t z +
          ‖z‖ * posteriorDenominatorReal κ c t z) := by
  let v := ouPosteriorVariance c t
  let K : (ℝ × ℝ) → ℝ := fun x =>
    additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) z
  let a := |(1 - t)⁻¹|
  have hv : 0 < v := ouPosteriorVariance_pos hc ht
  have hKint := additiveGaussianKernelReal_integrable_source hv κ c t z
  have hM1int := posteriorSourceFirstMoment_integrable
    (κ := κ) hc ht z
  have hMterm : Integrable (fun x : ℝ × ℝ =>
      2 * ‖x‖ * K x) standardGaussianMeasure := by
    simpa [K, v, mul_assoc] using hM1int.const_mul 2
  have hKterm : Integrable (fun x : ℝ × ℝ =>
      ‖z‖ * K x) standardGaussianMeasure := by
    simpa [K, v] using hKint.const_mul ‖z‖
  have hmajorant : Integrable (fun x : ℝ × ℝ =>
      a * (2 * ‖x‖ * K x + ‖z‖ * K x)) standardGaussianMeasure :=
    (hMterm.add hKterm).const_mul a
  have hMIntegral : (∫ x, 2 * ‖x‖ * K x ∂standardGaussianMeasure) =
      2 * posteriorSourceFirstMoment κ c t z := by
    rw [show (fun x : ℝ × ℝ => 2 * ‖x‖ * K x) =
        fun x => 2 * (‖x‖ * K x) by funext x; ring,
      integral_const_mul]
    rfl
  have hDIntegral : (∫ x, K x ∂standardGaussianMeasure) =
      posteriorDenominatorReal κ c t z := by
    dsimp [K, v]
    exact (posteriorDenominatorReal_eq_source_integral hc ht z).symm
  unfold posteriorNumerator
  calc
    ‖∫ x, posteriorNumeratorIntegrand κ c t z x
        ∂standardGaussianMeasure‖ ≤
        ∫ x, a * (2 * ‖x‖ * K x + ‖z‖ * K x)
          ∂standardGaussianMeasure := by
      apply norm_integral_le_of_norm_le hmajorant
      exact Filter.Eventually.of_forall fun x => by
        have hpoint := posteriorNumeratorIntegrand_norm_le_likelihood
          (κ := κ) hc ht z x
        dsimp [a, K, v]
        exact hpoint.trans_eq (by ring)
    _ = a * (2 * posteriorSourceFirstMoment κ c t z +
          ‖z‖ * posteriorDenominatorReal κ c t z) := by
      rw [integral_const_mul, integral_add hMterm hKterm,
        hMIntegral, integral_const_mul, hDIntegral]
    _ = _ := by rfl

/-- Exact growth reduction for the actual full posterior velocity.  A global
linear-growth theorem is now equivalent to obtaining a global linear bound
for the displayed conditional first moment. -/
theorem norm_posteriorVelocity_le_conditionalFirstMoment
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    ‖posteriorVelocity κ c t z‖ ≤
      |(1 - t)⁻¹| *
        (2 * posteriorConditionalFirstMoment κ c t z + ‖z‖) := by
  let D := posteriorDenominatorReal κ c t z
  let M := posteriorSourceFirstMoment κ c t z
  have hD : 0 < D := posteriorDenominatorReal_pos hc ht z
  have hnum := norm_posteriorNumerator_le_conditional_components
    (κ := κ) hc ht z
  unfold posteriorVelocity branchVelocity
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hD]
  calc
    D⁻¹ * ‖posteriorNumerator κ c t z‖ ≤
        D⁻¹ * (|(1 - t)⁻¹| * (2 * M + ‖z‖ * D)) :=
      mul_le_mul_of_nonneg_left hnum (inv_pos.mpr hD).le
    _ = |(1 - t)⁻¹| * (2 * (M / D) + ‖z‖) := by
      field_simp [ne_of_gt hD]
    _ = |(1 - t)⁻¹| *
        (2 * posteriorConditionalFirstMoment κ c t z + ‖z‖) := by
      rfl

/-- Once the missing conditional-moment estimate is supplied, the desired
linear velocity growth follows with no further posterior algebra. -/
theorem norm_posteriorVelocity_le_linear_of_conditionalFirstMoment
    {κ c t A B : ℝ} (hc : 0 < c) (ht : t < 1)
    (hcond : ∀ z : ℝ × ℝ,
      posteriorConditionalFirstMoment κ c t z ≤ A + B * ‖z‖)
    (z : ℝ × ℝ) :
    ‖posteriorVelocity κ c t z‖ ≤
      (2 * |(1 - t)⁻¹| * A) +
        (|(1 - t)⁻¹| * (2 * B + 1)) * ‖z‖ := by
  have hbase := norm_posteriorVelocity_le_conditionalFirstMoment
    (κ := κ) hc ht z
  have ha : 0 ≤ |(1 - t)⁻¹| := abs_nonneg _
  calc
    ‖posteriorVelocity κ c t z‖ ≤
        |(1 - t)⁻¹| *
          (2 * posteriorConditionalFirstMoment κ c t z + ‖z‖) := hbase
    _ ≤ |(1 - t)⁻¹| * (2 * (A + B * ‖z‖) + ‖z‖) := by
      gcongr
      exact hcond z
    _ = (2 * |(1 - t)⁻¹| * A) +
        (|(1 - t)⁻¹| * (2 * B + 1)) * ‖z‖ := by ring

/-- Preterminal continuation gate in its uniform form.  Thus the only missing
analytic input for a uniform linear velocity bound on `t ∈ [0,T]` is the
corresponding uniform conditional-first-moment estimate. -/
theorem norm_posteriorVelocity_le_preterminal_linear_of_conditionalFirstMoment
    {κ c T A B : ℝ} (hc : 0 < c) (hT : T < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcond : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : ℝ × ℝ,
      posteriorConditionalFirstMoment κ c t z ≤ A + B * ‖z‖)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (z : ℝ × ℝ) :
    ‖posteriorVelocity κ c t z‖ ≤
      (2 * (1 - T)⁻¹ * A) +
        ((1 - T)⁻¹ * (2 * B + 1)) * ‖z‖ := by
  have ht1 : t < 1 := ht.2.trans_lt hT
  have hbase := norm_posteriorVelocity_le_linear_of_conditionalFirstMoment
    (κ := κ) hc ht1 (fun z => hcond t ht z) z
  have hgap :=
    VPSP.RadialTwistPosteriorNumeratorCompactCylinder.abs_inv_one_sub_le_compact
      ht.2 hT
  have hq : 0 ≤ (1 - T)⁻¹ := (inv_pos.mpr (sub_pos.mpr hT)).le
  have hinner : 0 ≤ 2 * A + (2 * B + 1) * ‖z‖ := by positivity
  calc
    ‖posteriorVelocity κ c t z‖ ≤
        2 * |(1 - t)⁻¹| * A +
          |(1 - t)⁻¹| * (2 * B + 1) * ‖z‖ := hbase
    _ = |(1 - t)⁻¹| *
        (2 * A + (2 * B + 1) * ‖z‖) := by ring
    _ ≤ (1 - T)⁻¹ *
        (2 * A + (2 * B + 1) * ‖z‖) :=
      mul_le_mul_of_nonneg_right hgap hinner
    _ = (2 * (1 - T)⁻¹ * A) +
        ((1 - T)⁻¹ * (2 * B + 1)) * ‖z‖ := by ring

end

end VPSP.RadialTwistPosteriorVelocityGrowth

#print axioms VPSP.RadialTwistPosteriorVelocityGrowth.posteriorSourceFirstMoment_integrable
#print axioms VPSP.RadialTwistPosteriorVelocityGrowth.norm_posteriorVelocity_le_conditionalFirstMoment

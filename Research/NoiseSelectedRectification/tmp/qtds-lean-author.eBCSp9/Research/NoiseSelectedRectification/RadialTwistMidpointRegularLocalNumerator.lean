import Research.NoiseSelectedRectification.RadialTwistMidpointRegularLocalLaplace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Vector local Laplace numerator at an arbitrary regular midpoint root

This module attaches the literal positive-noise posterior response to the
genuine source-chart integral constructed in the scalar local Laplace layer.
It proves the vector-valued change-of-variables identity and rescales it on
the same derived target box.  The final theorem identifies its vanishing
refresh limit with the Jacobian-weighted branch drift.
-/

namespace VPSP.RadialTwistMidpointRegularLocalNumerator

open Filter Set Topology MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistMidpointInfiniteRadialFibers
open VPSP.RadialTwistMidpointRegularLocalChart
open VPSP.RadialTwistMidpointRegularLocalLaplace
open VPSP.TranslatedDilatedGaussianMass
open VPSP.TranslatedDilatedIntegral

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Literal midpoint posterior response before the refresh limit. -/
def midpointConditionalResponse (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 - (1 / 2 : ℝ))⁻¹ •
    (affineRadialTwist Real.pi z - ((1, 0) : ℝ × ℝ))

/-- Genuine vector numerator over one proof-derived regular source chart. -/
def midpointRegularLocalSourceNumerator
    (c : ℝ) (x : midpointPiFiber) : ℝ × ℝ :=
  ∫ z in midpointRegularChartSource x,
    (additiveGaussianKernelReal (ouPosteriorVariance c (1 / 2 : ℝ))
        (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z) (1, 0) *
      (standardGaussianDensity z).toReal) •
        midpointConditionalResponse z ∂volume

/-- Vector target-chart integrand after the genuine Jacobian cancellation. -/
def midpointRegularChartNumeratorIntegrand
    (c : ℝ) (x : midpointPiFiber) (y : ℝ × ℝ) : ℝ × ℝ :=
  (additiveGaussianKernelReal (ouPosteriorVariance c (1 / 2 : ℝ))
      (ouContractedInterpolation Real.pi c (1 / 2 : ℝ)
        ((midpointRegularLocalHomeomorph x).symm y)) (1, 0) *
    midpointRegularChartAmplitude x y) •
      midpointConditionalResponse ((midpointRegularLocalHomeomorph x).symm y)

/-- Exact vector-valued CoV identity for the actual local source numerator. -/
theorem midpointRegularLocalSourceNumerator_cov
    (c : ℝ) (x : midpointPiFiber) :
    midpointRegularLocalSourceNumerator c x =
      ∫ y in localBox ((1, 0) : ℝ × ℝ)
          (midpointRegularTargetRadius x) 1,
        midpointRegularChartNumeratorIntegrand c x y ∂volume := by
  let S := midpointRegularChartSource x
  let F : ℝ × ℝ → ℝ × ℝ :=
    straightInterpolation Real.pi (1 / 2 : ℝ)
  let D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
    straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
  let g : ℝ × ℝ → ℝ × ℝ := fun y =>
    midpointRegularChartNumeratorIntegrand c x y
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    (isCompact_midpointRegularChartSource x).measurableSet
    (fun z _ =>
      (hasFDerivAt_straightInterpolation Real.pi (1 / 2 : ℝ) z).hasFDerivWithinAt)
    (straightInterpolation_injOn_midpointRegularChartSource x) g
  rw [straightInterpolation_image_midpointRegularChartSource] at hcov
  unfold midpointRegularLocalSourceNumerator
  rw [hcov]
  dsimp only [g, F, D]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem
    (isCompact_midpointRegularChartSource x).measurableSet] with z hz
  have hzSource := midpointRegularChartSource_subset_source x hz
  have hinv : (midpointRegularLocalHomeomorph x).symm
      (straightInterpolation Real.pi (1 / 2 : ℝ) z) = z := by
    simpa [midpointRegularLocalHomeomorph_coe] using
      (midpointRegularLocalHomeomorph x).left_inv hzSource
  have hyBox : straightInterpolation Real.pi (1 / 2 : ℝ) z ∈
      localBox ((1, 0) : ℝ × ℝ) (midpointRegularTargetRadius x) 1 := by
    rw [← straightInterpolation_image_midpointRegularChartSource]
    exact ⟨z, hz, rfl⟩
  have hdet : (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det ≠ 0 := by
    have h := midpointRegularTargetBox_det_ne_zero x hyBox
    rw [hinv] at h
    exact h
  unfold midpointRegularChartNumeratorIntegrand
  simp only [midpointRegularChartAmplitude, hinv, smul_smul]
  congr 1
  field_simp [abs_ne_zero.mpr hdet]

/-- Vector integrand in fixed likelihood-scale coordinates. -/
def midpointRegularRescaledNumeratorIntegrand
    (x : midpointPiFiber) (epsilon : ℝ) (xi : ℝ × ℝ) : ℝ × ℝ :=
  midpointRegularRescaledIntegrand x epsilon xi •
    midpointConditionalResponse
      ((midpointRegularLocalHomeomorph x).symm
        (((1, 0) : ℝ × ℝ) + epsilon • xi))

private theorem localBox_scale_cancel
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (x : midpointPiFiber) :
    localBox ((1, 0) : ℝ × ℝ) epsilon
        (midpointRegularTargetRadius x / epsilon) =
      localBox ((1, 0) : ℝ × ℝ)
        (midpointRegularTargetRadius x) 1 := by
  unfold localBox
  have hepsilon0 : epsilon ≠ 0 := ne_of_gt hepsilon
  congr 1 <;> field_simp [hepsilon0]

private theorem midpoint_variance_sq (epsilon : ℝ) :
    ouPosteriorVariance (epsilon ^ 2) (1 / 2 : ℝ) = epsilon ^ 2 / 4 := by
  unfold ouPosteriorVariance
  ring

private theorem radiusSquared_neg (z : ℝ × ℝ) :
    radiusSquared (-z) = radiusSquared z := by
  unfold radiusSquared
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

private theorem radiusSquared_smul (a : ℝ) (z : ℝ × ℝ) :
    radiusSquared (a • z) = a ^ 2 * radiusSquared z := by
  change (a * z.1) ^ 2 + (a * z.2) ^ 2 =
    a ^ 2 * (z.1 ^ 2 + z.2 ^ 2)
  ring

private theorem rescaled_kernel_identity
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (m : ℝ × ℝ) :
    epsilon ^ 2 *
        additiveGaussianKernelReal
          (ouPosteriorVariance (epsilon ^ 2) (1 / 2 : ℝ)) m (1, 0) =
      (2 / Real.pi) * Real.exp
        (-2 * radiusSquared (epsilon⁻¹ • (m - (1, 0)))) := by
  have hepsilon0 : epsilon ≠ 0 := ne_of_gt hepsilon
  rw [midpoint_variance_sq]
  unfold additiveGaussianKernelReal
  rw [show ((1, 0) : ℝ × ℝ) - m = -(m - (1, 0)) by abel,
    radiusSquared_neg, radiusSquared_smul]
  have hprefactor : epsilon ^ 2 *
      (2 * Real.pi * (epsilon ^ 2 / 4))⁻¹ = 2 / Real.pi := by
    field_simp [hepsilon0, Real.pi_ne_zero]
    ring
  have hexponent :
      -(radiusSquared (m - (1, 0))) / (2 * (epsilon ^ 2 / 4)) =
        -2 * (epsilon⁻¹ ^ 2 * radiusSquared (m - (1, 0))) := by
    field_simp [hepsilon0]
    ring
  calc
    epsilon ^ 2 * ((2 * Real.pi * (epsilon ^ 2 / 4))⁻¹ *
        Real.exp (-(radiusSquared (m - (1, 0))) /
          (2 * (epsilon ^ 2 / 4)))) =
        (epsilon ^ 2 * (2 * Real.pi * (epsilon ^ 2 / 4))⁻¹) *
          Real.exp (-(radiusSquared (m - (1, 0))) /
            (2 * (epsilon ^ 2 / 4))) := by ring
    _ = (2 / Real.pi) * Real.exp
        (-2 * (epsilon⁻¹ ^ 2 * radiusSquared (m - (1, 0)))) := by
      rw [hprefactor, hexponent]

/-- Exact fixed-scale representation of the genuine vector source integral. -/
theorem midpointRegularLocalSourceNumerator_eq_rescaled
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (x : midpointPiFiber) :
    midpointRegularLocalSourceNumerator (epsilon ^ 2) x =
      ∫ xi : ℝ × ℝ,
        midpointRegularRescaledNumeratorIntegrand x epsilon xi ∂volume := by
  rw [midpointRegularLocalSourceNumerator_cov]
  rw [← localBox_scale_cancel hepsilon x]
  rw [integral_localBox_eq_smul _ hepsilon ((1, 0) : ℝ × ℝ)
    (midpointRegularTargetRadius x / epsilon)]
  rw [← integral_smul]
  rw [← integral_indicator (by
    exact measurableSet_Icc.prod measurableSet_Icc :
      MeasurableSet (xiBox (midpointRegularTargetRadius x / epsilon)))]
  apply integral_congr_ae
  filter_upwards with xi
  by_cases hxi : xi ∈ xiBox (midpointRegularTargetRadius x / epsilon)
  · rw [Set.indicator_of_mem hxi, midpointRegularRescaledNumeratorIntegrand,
      midpointRegularRescaledIntegrand, Set.indicator_of_mem hxi]
    unfold midpointRegularChartNumeratorIntegrand
    suffices hscalar : epsilon ^ 2 *
        (additiveGaussianKernelReal
          (ouPosteriorVariance (epsilon ^ 2) (1 / 2 : ℝ))
          (ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
            ((midpointRegularLocalHomeomorph x).symm
              (((1, 0) : ℝ × ℝ) + epsilon • xi))) (1, 0) *
          midpointRegularChartAmplitude x
            (((1, 0) : ℝ × ℝ) + epsilon • xi)) =
        (2 / Real.pi) * Real.exp
          (-2 * radiusSquared (midpointRegularRescaledCentre x epsilon xi)) *
            midpointRegularChartAmplitude x
              (((1, 0) : ℝ × ℝ) + epsilon • xi) by
      rw [smul_smul, hscalar]
    rw [show epsilon ^ 2 *
        (additiveGaussianKernelReal
          (ouPosteriorVariance (epsilon ^ 2) (1 / 2 : ℝ))
          (ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
            ((midpointRegularLocalHomeomorph x).symm
              (((1, 0) : ℝ × ℝ) + epsilon • xi))) (1, 0) *
          midpointRegularChartAmplitude x
            (((1, 0) : ℝ × ℝ) + epsilon • xi)) =
        (epsilon ^ 2 * additiveGaussianKernelReal
          (ouPosteriorVariance (epsilon ^ 2) (1 / 2 : ℝ))
          (ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
            ((midpointRegularLocalHomeomorph x).symm
              (((1, 0) : ℝ × ℝ) + epsilon • xi))) (1, 0)) *
          midpointRegularChartAmplitude x
            (((1, 0) : ℝ × ℝ) + epsilon • xi) by ring]
    rw [rescaled_kernel_identity hepsilon]
    rfl
  · simp [midpointRegularRescaledNumeratorIntegrand,
      midpointRegularRescaledIntegrand, hxi]

theorem continuous_midpointConditionalResponse :
    Continuous midpointConditionalResponse := by
  unfold midpointConditionalResponse
  have h : Continuous (fun z : ℝ × ℝ =>
      affineRadialTwist Real.pi z - ((1, 0) : ℝ × ℝ)) :=
    (continuous_affineRadialTwist Real.pi).sub continuous_const
  exact h.const_smul ((1 - (1 / 2 : ℝ))⁻¹)

theorem midpointConditionalResponse_root (x : midpointPiFiber) :
    midpointConditionalResponse x.1 =
      affineRadialTwist Real.pi x.1 - x.1 := by
  unfold midpointConditionalResponse
  exact (conditional_displacement_eq_inv_smul
    (by norm_num : (1 / 2 : ℝ) ≠ 1) x.2.symm).symm

private theorem norm_midpointConditionalResponse_le
    {B : ℝ} {z : ℝ × ℝ} (hz : ‖z‖ ≤ B) :
    ‖midpointConditionalResponse z‖ ≤ 2 * (2 * B + 1) := by
  unfold midpointConditionalResponse
  rw [norm_smul, Real.norm_eq_abs]
  norm_num
  calc
    ‖affineRadialTwist Real.pi z - ((1, 0) : ℝ × ℝ)‖ ≤
        ‖affineRadialTwist Real.pi z‖ + ‖((1, 0) : ℝ × ℝ)‖ :=
      norm_sub_le _ _
    _ ≤ 2 * B + 1 := by
      have htwist := norm_affineRadialTwist_le_two Real.pi z
      have : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by
        simp [Prod.norm_def]
      rw [this]
      gcongr
      exact htwist.trans (by gcongr)

private theorem radiusSquared_add_lower (u v : ℝ × ℝ) :
    radiusSquared u / 2 - radiusSquared v ≤ radiusSquared (u + v) := by
  unfold radiusSquared
  dsimp
  nlinarith [sq_nonneg (u.1 + 2 * v.1), sq_nonneg (u.2 + 2 * v.2)]

private theorem midpoint_shift_coefficient_le_epsilon_half
    {epsilon : ℝ} (hepsilon : epsilon ∈ Ioc (0 : ℝ) 1) :
    |epsilon⁻¹ * ((1 - (1 / 2 : ℝ)) *
      (ouRetainedScale (epsilon ^ 2) - 1))| ≤ epsilon / 2 := by
  have hepsilon0 : epsilon ≠ 0 := ne_of_gt hepsilon.1
  have hepsilonSq : epsilon ^ 2 ≤ 1 := by
    nlinarith [mul_self_le_mul_self hepsilon.1.le hepsilon.2]
  have hsqrtSq : Real.sqrt (1 - epsilon ^ 2) ^ 2 = 1 - epsilon ^ 2 := by
    rw [Real.sq_sqrt]
    linarith
  have hrat : Real.sqrt (1 - epsilon ^ 2) - 1 =
      -(epsilon ^ 2) / (1 + Real.sqrt (1 - epsilon ^ 2)) := by
    field_simp [show 1 + Real.sqrt (1 - epsilon ^ 2) ≠ 0 by positivity]
    nlinarith
  unfold ouRetainedScale
  have hcoef : epsilon⁻¹ * ((1 - (1 / 2 : ℝ)) *
      (Real.sqrt (1 - epsilon ^ 2) - 1)) =
      -epsilon / (2 * (1 + Real.sqrt (1 - epsilon ^ 2))) := by
    rw [hrat]
    field_simp [hepsilon0,
      show 1 + Real.sqrt (1 - epsilon ^ 2) ≠ 0 by positivity]
    ring
  rw [hcoef, abs_div, abs_neg, abs_of_pos hepsilon.1,
    abs_of_pos (show 0 < 2 * (1 + Real.sqrt (1 - epsilon ^ 2)) by positivity)]
  apply (div_le_iff₀ (show 0 < 2 * (1 + Real.sqrt (1 - epsilon ^ 2)) by
    positivity)).2
  have hsqrt0 := Real.sqrt_nonneg (1 - epsilon ^ 2)
  calc
    epsilon = epsilon * 1 := by ring
    _ ≤ epsilon * (1 + Real.sqrt (1 - epsilon ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hepsilon.1.le
    _ = epsilon / 2 * (2 * (1 + Real.sqrt (1 - epsilon ^ 2))) := by ring

private theorem midpoint_shift_coefficient_bound
    {epsilon : ℝ} (hepsilon : epsilon ∈ Ioc (0 : ℝ) 1) :
    |epsilon⁻¹ * ((1 - (1 / 2 : ℝ)) *
      (ouRetainedScale (epsilon ^ 2) - 1))| ≤ 1 / 2 := by
  exact (midpoint_shift_coefficient_le_epsilon_half hepsilon).trans (by
    linarith [hepsilon.2])

private theorem rescaledCentre_eq_add_shift
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (x : midpointPiFiber)
    {xi : ℝ × ℝ}
    (hxi : xi ∈ xiBox (midpointRegularTargetRadius x / epsilon)) :
    midpointRegularRescaledCentre x epsilon xi =
      xi + (epsilon⁻¹ * ((1 - (1 / 2 : ℝ)) *
        (ouRetainedScale (epsilon ^ 2) - 1))) •
          ((midpointRegularLocalHomeomorph x).symm
            (((1, 0) : ℝ × ℝ) + epsilon • xi)) := by
  let y := ((1, 0) : ℝ × ℝ) + epsilon • xi
  have hy : y ∈ localBox ((1, 0) : ℝ × ℝ)
      (midpointRegularTargetRadius x) 1 := by
    rw [← localBox_scale_cancel hepsilon x]
    exact (add_smul_mem_localBox_iff hepsilon).mpr hxi
  have hright := (midpointRegularLocalHomeomorph x).right_inv
    (midpointRegularTargetBox_subset x hy)
  rw [midpointRegularLocalHomeomorph_coe] at hright
  dsimp only [y] at hy hright ⊢
  unfold midpointRegularRescaledCentre
  rw [show ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
        ((midpointRegularLocalHomeomorph x).symm
          (((1, 0) : ℝ × ℝ) + epsilon • xi)) - (1, 0) =
      ((((1, 0) : ℝ × ℝ) + epsilon • xi) - (1, 0)) +
        (ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
          ((midpointRegularLocalHomeomorph x).symm
            (((1, 0) : ℝ × ℝ) + epsilon • xi)) -
        straightInterpolation Real.pi (1 / 2 : ℝ)
          ((midpointRegularLocalHomeomorph x).symm
            (((1, 0) : ℝ × ℝ) + epsilon • xi))) by rw [hright]; abel]
  rw [ouContractedInterpolation_sub_straightInterpolation]
  simp only [add_sub_cancel_left]
  rw [smul_add, inv_smul_smul₀ (ne_of_gt hepsilon), smul_smul]

private theorem eventually_mem_rescaled_box (x : midpointPiFiber) (xi : ℝ × ℝ) :
    ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      xi ∈ xiBox (midpointRegularTargetRadius x / epsilon) := by
  let A := max |xi.1| |xi.2| + 1
  have hA : 0 < A := by
    dsimp [A]
    have hmax : 0 ≤ max |xi.1| |xi.2| :=
      (abs_nonneg xi.1).trans (le_max_left _ _)
    linarith
  have hr := midpointRegularTargetRadius_pos x
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hA)] with epsilon hepsilon
  have hbound : A < midpointRegularTargetRadius x / epsilon := by
    rw [lt_div_iff₀ hepsilon.1]
    calc
      A * epsilon < A * (midpointRegularTargetRadius x / A) :=
        mul_lt_mul_of_pos_left hepsilon.2 hA
      _ = midpointRegularTargetRadius x := by field_simp [ne_of_gt hA]
  constructor
  · constructor
    · have := neg_abs_le xi.1
      linarith [le_max_left |xi.1| |xi.2|]
    · have hcoord : |xi.1| < A :=
        (le_max_left |xi.1| |xi.2|).trans_lt (by dsimp [A]; linarith)
      exact (le_abs_self xi.1).trans (hcoord.trans hbound).le
  · constructor
    · have := neg_abs_le xi.2
      linarith [le_max_right |xi.1| |xi.2|]
    · have hcoord : |xi.2| < A :=
        (le_max_right |xi.1| |xi.2|).trans_lt (by dsimp [A]; linarith)
      exact (le_abs_self xi.2).trans (hcoord.trans hbound).le

private theorem integrable_planar_exp_neg_radiusSquared :
    Integrable (fun xi : ℝ × ℝ => Real.exp (-radiusSquared xi)) volume := by
  have hreal : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) := by
    convert (integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one) using 1
    funext u
    congr 1
    ring
  rw [Measure.volume_eq_prod]
  have hprod := hreal.mul_prod hreal
  apply hprod.congr
  filter_upwards with xi
  unfold radiusSquared
  rw [neg_add, Real.exp_add]

/-- Quantitative local vector CoV/Laplace theorem at an arbitrary point of
the complete regular fiber. -/
theorem midpointRegularLocalSourceNumerator_tendsto
    (x : midpointPiFiber) :
    Tendsto (fun c : ℝ => midpointRegularLocalSourceNumerator c x)
      (𝓝[>] (0 : ℝ)) (𝓝 (midpointPiFiberBranchNumerator x.1)) := by
  obtain ⟨B, M, hB0, hM0, hB, hM⟩ := exists_midpointRegularChartBounds x
  let responseBound : ℝ := 2 * (2 * B + 1)
  let bound : ℝ × ℝ → ℝ := fun xi =>
    (responseBound * ((2 / Real.pi) * M * Real.exp (B ^ 2))) *
      Real.exp (-radiusSquared xi)
  have hresponseBound0 : 0 ≤ responseBound := by
    dsimp [responseBound]
    positivity
  have hboundInt : Integrable bound volume :=
    integrable_planar_exp_neg_radiusSquared.const_mul _
  have hmeas : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (midpointRegularRescaledNumeratorIntegrand x epsilon) volume := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with epsilon hepsilon
    let Q := xiBox (midpointRegularTargetRadius x / epsilon)
    have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    rw [show midpointRegularRescaledNumeratorIntegrand x epsilon =
        Q.indicator (fun xi : ℝ × ℝ =>
          ((2 / Real.pi) * Real.exp (-2 * radiusSquared
            (midpointRegularRescaledCentre x epsilon xi)) *
              midpointRegularChartAmplitude x
                (((1, 0) : ℝ × ℝ) + epsilon • xi)) •
            midpointConditionalResponse
              ((midpointRegularLocalHomeomorph x).symm
                (((1, 0) : ℝ × ℝ) + epsilon • xi))) by
      funext xi
      by_cases hxi : xi ∈ Q
      · simp [midpointRegularRescaledNumeratorIntegrand,
          midpointRegularRescaledIntegrand, Q, hxi]
      · simp [midpointRegularRescaledNumeratorIntegrand,
          midpointRegularRescaledIntegrand, Q, hxi]]
    rw [aestronglyMeasurable_indicator_iff hQ]
    have hmap : ContinuousOn
        (fun xi : ℝ × ℝ =>
          ((1, 0) : ℝ × ℝ) + epsilon • xi) Q := by fun_prop
    have hmaps : MapsTo
        (fun xi : ℝ × ℝ =>
          ((1, 0) : ℝ × ℝ) + epsilon • xi)
        Q (localBox ((1, 0) : ℝ × ℝ)
          (midpointRegularTargetRadius x) 1) := by
      intro xi hxi
      rw [← localBox_scale_cancel hepsilon.1 x]
      exact (add_smul_mem_localBox_iff hepsilon.1).mpr hxi
    have hinv : ContinuousOn
        (fun xi => (midpointRegularLocalHomeomorph x).symm
          (((1, 0) : ℝ × ℝ) + epsilon • xi)) Q :=
      ((midpointRegularLocalHomeomorph x).continuousOn_symm.mono
        (midpointRegularTargetBox_subset x)).comp hmap hmaps
    have hamp : ContinuousOn
        (fun xi => midpointRegularChartAmplitude x
          (((1, 0) : ℝ × ℝ) + epsilon • xi)) Q :=
      (continuousOn_midpointRegularChartAmplitude x).comp hmap hmaps
    have hresp : ContinuousOn
        (fun xi => midpointConditionalResponse
          ((midpointRegularLocalHomeomorph x).symm
            (((1, 0) : ℝ × ℝ) + epsilon • xi))) Q :=
      continuous_midpointConditionalResponse.comp_continuousOn hinv
    have hcentre : ContinuousOn
        (midpointRegularRescaledCentre x epsilon) Q := by
      unfold midpointRegularRescaledCentre
      have hinner : ContinuousOn
          (fun xi => ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
              ((midpointRegularLocalHomeomorph x).symm
                (((1, 0) : ℝ × ℝ) + epsilon • xi)) -
            ((1, 0) : ℝ × ℝ)) Q :=
        (continuous_ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ)).comp_continuousOn
          hinv |>.sub continuousOn_const
      exact hinner.const_smul epsilon⁻¹
    have hfst : ContinuousOn
        (fun xi => (midpointRegularRescaledCentre x epsilon xi).1) Q :=
      continuous_fst.comp_continuousOn hcentre
    have hsnd : ContinuousOn
        (fun xi => (midpointRegularRescaledCentre x epsilon xi).2) Q :=
      continuous_snd.comp_continuousOn hcentre
    have hrad : ContinuousOn
        (fun xi => radiusSquared (midpointRegularRescaledCentre x epsilon xi)) Q := by
      unfold radiusSquared
      exact (hfst.pow 2).add (hsnd.pow 2)
    have hscalar : ContinuousOn
        (fun xi => (2 / Real.pi) * Real.exp (-2 * radiusSquared
          (midpointRegularRescaledCentre x epsilon xi)) *
            midpointRegularChartAmplitude x
              (((1, 0) : ℝ × ℝ) + epsilon • xi)) Q :=
      (continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hrad))).mul hamp
    exact (hscalar.smul hresp).aemeasurable hQ |>.aestronglyMeasurable
  have hdom : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      ∀ᵐ xi ∂volume,
        ‖midpointRegularRescaledNumeratorIntegrand x epsilon xi‖ ≤ bound xi := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with epsilon hepsilon
    filter_upwards with xi
    by_cases hxi : xi ∈ xiBox (midpointRegularTargetRadius x / epsilon)
    · have hy : ((1, 0) : ℝ × ℝ) + epsilon • xi ∈
          localBox ((1, 0) : ℝ × ℝ)
            (midpointRegularTargetRadius x) 1 := by
        rw [← localBox_scale_cancel hepsilon.1 x]
        exact (add_smul_mem_localBox_iff hepsilon.1).mpr hxi
      have hamp := hM _ hy
      have hinvBound := hB _ hy
      have hresp : ‖midpointConditionalResponse
          ((midpointRegularLocalHomeomorph x).symm
            (((1, 0) : ℝ × ℝ) + epsilon • xi))‖ ≤ responseBound := by
        exact norm_midpointConditionalResponse_le hinvBound
      have hshiftNorm : ‖
          (epsilon⁻¹ * ((1 - (1 / 2 : ℝ)) *
            (ouRetainedScale (epsilon ^ 2) - 1))) •
            ((midpointRegularLocalHomeomorph x).symm
              (((1, 0) : ℝ × ℝ) + epsilon • xi))‖ ≤ B / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul
          (midpoint_shift_coefficient_bound hepsilon)
          hinvBound (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      let shift :=
        (epsilon⁻¹ * ((1 - (1 / 2 : ℝ)) *
          (ouRetainedScale (epsilon ^ 2) - 1))) •
          ((midpointRegularLocalHomeomorph x).symm
            (((1, 0) : ℝ × ℝ) + epsilon • xi))
      have hshiftRad : radiusSquared shift ≤ B ^ 2 / 2 := by
        calc
          radiusSquared shift ≤ 2 * ‖shift‖ ^ 2 := radiusSquared_le_two_productNormSq _
          _ ≤ 2 * (B / 2) ^ 2 := by gcongr
          _ = B ^ 2 / 2 := by ring
      have hcentre := rescaledCentre_eq_add_shift hepsilon.1 x hxi
      change midpointRegularRescaledCentre x epsilon xi = xi + shift at hcentre
      have hrad := radiusSquared_add_lower xi shift
      rw [← hcentre] at hrad
      have hexp : Real.exp (-2 * radiusSquared
          (midpointRegularRescaledCentre x epsilon xi)) ≤
          Real.exp (B ^ 2) * Real.exp (-radiusSquared xi) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith
      have hscalar : ‖midpointRegularRescaledIntegrand x epsilon xi‖ ≤
          ((2 / Real.pi) * M * Real.exp (B ^ 2)) *
            Real.exp (-radiusSquared xi) := by
        rw [midpointRegularRescaledIntegrand, Set.indicator_of_mem hxi]
        simp only [Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : 0 < 2 / Real.pi),
          abs_of_pos (Real.exp_pos _)]
        calc
          (2 / Real.pi) * Real.exp (-2 * radiusSquared
              (midpointRegularRescaledCentre x epsilon xi)) *
                ‖midpointRegularChartAmplitude x
                  (((1, 0) : ℝ × ℝ) + epsilon • xi)‖ ≤
              (2 / Real.pi) *
                (Real.exp (B ^ 2) * Real.exp (-radiusSquared xi)) * M := by
            gcongr
          _ = ((2 / Real.pi) * M * Real.exp (B ^ 2)) *
                Real.exp (-radiusSquared xi) := by ring
      rw [midpointRegularRescaledNumeratorIntegrand, norm_smul]
      calc
        ‖midpointRegularRescaledIntegrand x epsilon xi‖ *
            ‖midpointConditionalResponse
              ((midpointRegularLocalHomeomorph x).symm
                (((1, 0) : ℝ × ℝ) + epsilon • xi))‖ ≤
            (((2 / Real.pi) * M * Real.exp (B ^ 2)) *
              Real.exp (-radiusSquared xi)) * responseBound :=
          mul_le_mul hscalar hresp (norm_nonneg _) (by positivity)
        _ = bound xi := by unfold bound; ring
    · rw [midpointRegularRescaledNumeratorIntegrand,
        midpointRegularRescaledIntegrand, Set.indicator_of_notMem hxi, zero_smul,
        norm_zero]
      unfold bound
      positivity
  have hpoint : ∀ᵐ xi ∂volume,
      Tendsto
        (fun epsilon : ℝ =>
          midpointRegularRescaledNumeratorIntegrand x epsilon xi)
        (𝓝[>] (0 : ℝ))
        (𝓝 (((2 / Real.pi) * Real.exp (-2 * radiusSquared xi) *
          midpointPiFiberBranchWeight x.1) •
            (affineRadialTwist Real.pi x.1 - x.1))) := by
    filter_upwards with xi
    have hmem := eventually_mem_rescaled_box x xi
    have hyT : Tendsto
        (fun epsilon : ℝ => ((1, 0) : ℝ × ℝ) + epsilon • xi)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1, 0) : ℝ × ℝ)) := by
      have he : Tendsto (fun epsilon : ℝ => epsilon)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left inf_le_left
      simpa using tendsto_const_nhds.add (he.smul_const xi)
    have hinvT : Tendsto
        (fun epsilon : ℝ => (midpointRegularLocalHomeomorph x).symm
          (((1, 0) : ℝ × ℝ) + epsilon • xi))
        (𝓝[>] (0 : ℝ)) (𝓝 x.1) := by
      rw [← midpointRegularLocalHomeomorph_symm_target x]
      exact ((midpointRegularLocalHomeomorph x).continuousAt_symm
        (midpointRegularLocalHomeomorph_target_mem x)).tendsto.comp hyT
    have hamp : Tendsto
        (fun epsilon : ℝ => midpointRegularChartAmplitude x
          (((1, 0) : ℝ × ℝ) + epsilon • xi))
        (𝓝[>] (0 : ℝ)) (𝓝 (midpointPiFiberBranchWeight x.1)) := by
      rw [← midpointRegularChartAmplitude_target]
      have htargetBox : ((1, 0) : ℝ × ℝ) ∈
          localBox ((1, 0) : ℝ × ℝ)
            (midpointRegularTargetRadius x) 1 := by
        unfold localBox
        constructor <;> constructor <;> dsimp <;>
          linarith [midpointRegularTargetRadius_pos x]
      have hymem : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
          ((1, 0) : ℝ × ℝ) + epsilon • xi ∈
            localBox ((1, 0) : ℝ × ℝ)
              (midpointRegularTargetRadius x) 1 := by
        filter_upwards [hmem, self_mem_nhdsWithin] with epsilon hxi hepsilon
        rw [← localBox_scale_cancel hepsilon x]
        exact (add_smul_mem_localBox_iff hepsilon).mpr hxi
      exact (continuousOn_midpointRegularChartAmplitude x
        ((1, 0) : ℝ × ℝ) htargetBox).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hyT, hymem⟩)
    have hcentre : Tendsto
        (fun epsilon : ℝ => midpointRegularRescaledCentre x epsilon xi)
        (𝓝[>] (0 : ℝ)) (𝓝 xi) := by
      have hcoef : Tendsto
          (fun epsilon : ℝ => epsilon⁻¹ * ((1 - (1 / 2 : ℝ)) *
            (ouRetainedScale (epsilon ^ 2) - 1)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        apply squeeze_zero'
        · filter_upwards with epsilon
          exact norm_nonneg _
        · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
            with epsilon hepsilon
          have hsharp := midpoint_shift_coefficient_le_epsilon_half hepsilon
          simpa [Real.norm_eq_abs] using hsharp
        · have he : Tendsto (fun epsilon : ℝ => epsilon)
              (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left inf_le_left
          simpa using he.div_const (2 : ℝ)
      have hconst : Tendsto (fun _epsilon : ℝ => xi)
          (𝓝[>] (0 : ℝ)) (𝓝 xi) := tendsto_const_nhds
      have hshift := hcoef.smul hinvT
      have hadd : Tendsto
          (fun epsilon : ℝ => xi +
            (epsilon⁻¹ * ((1 - (1 / 2 : ℝ)) *
              (ouRetainedScale (epsilon ^ 2) - 1))) •
                (midpointRegularLocalHomeomorph x).symm
                  (((1, 0) : ℝ × ℝ) + epsilon • xi))
          (𝓝[>] (0 : ℝ)) (𝓝 xi) := by
        simpa using hconst.add hshift
      apply hadd.congr'
      filter_upwards [hmem, self_mem_nhdsWithin] with epsilon hxi hepsilon
      exact (rescaledCentre_eq_add_shift hepsilon x hxi).symm
    have hgauss : Tendsto
        (fun epsilon : ℝ => Real.exp (-2 * radiusSquared
          (midpointRegularRescaledCentre x epsilon xi)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-2 * radiusSquared xi))) := by
      have hrad : Continuous (fun z : ℝ × ℝ => -2 * radiusSquared z) := by
        unfold radiusSquared
        fun_prop
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (hrad.continuousAt.tendsto.comp hcentre)
    have hconst : Tendsto (fun _epsilon : ℝ => (2 / Real.pi : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 / Real.pi : ℝ)) := tendsto_const_nhds
    have hscalarBody : Tendsto
        (fun epsilon : ℝ =>
          (2 / Real.pi) * Real.exp (-2 * radiusSquared
            (midpointRegularRescaledCentre x epsilon xi)) *
              midpointRegularChartAmplitude x
                (((1, 0) : ℝ × ℝ) + epsilon • xi))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 / Real.pi) * Real.exp (-2 * radiusSquared xi) *
          midpointPiFiberBranchWeight x.1)) :=
      (hconst.mul hgauss).mul hamp
    have hscalar : Tendsto
        (fun epsilon : ℝ => midpointRegularRescaledIntegrand x epsilon xi)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 / Real.pi) * Real.exp (-2 * radiusSquared xi) *
          midpointPiFiberBranchWeight x.1)) := by
      apply hscalarBody.congr'
      filter_upwards [hmem] with epsilon hxi
      rw [midpointRegularRescaledIntegrand, Set.indicator_of_mem hxi]
    have hresp : Tendsto
        (fun epsilon : ℝ => midpointConditionalResponse
          ((midpointRegularLocalHomeomorph x).symm
            (((1, 0) : ℝ × ℝ) + epsilon • xi)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (affineRadialTwist Real.pi x.1 - x.1)) := by
      rw [← midpointConditionalResponse_root x]
      exact continuous_midpointConditionalResponse.continuousAt.tendsto.comp hinvT
    exact hscalar.smul hresp
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    bound hmeas hdom hboundInt hpoint
  have hscalarKernelIntegral :
      (∫ xi : ℝ × ℝ,
          (2 / Real.pi) * Real.exp (-2 * radiusSquared xi) *
            midpointPiFiberBranchWeight x.1 ∂volume) =
        midpointPiFiberBranchWeight x.1 := by
    rw [show (fun xi : ℝ × ℝ =>
        (2 / Real.pi) * Real.exp (-2 * radiusSquared xi) *
          midpointPiFiberBranchWeight x.1) =
      fun xi => (((2 / Real.pi) * Real.exp (-2 * xi.1 ^ 2)) *
        Real.exp (-2 * xi.2 ^ 2)) * midpointPiFiberBranchWeight x.1 by
      funext xi
      unfold radiusSquared
      rw [show -2 * (xi.1 ^ 2 + xi.2 ^ 2) =
        -2 * xi.1 ^ 2 + -2 * xi.2 ^ 2 by ring, Real.exp_add]
      ring]
    rw [Measure.volume_eq_prod, integral_mul_const]
    have hprod := integral_prod_mul (μ := volume) (ν := volume)
      (fun u : ℝ => (2 / Real.pi) * Real.exp (-2 * u ^ 2))
      (fun v : ℝ => Real.exp (-2 * v ^ 2))
    rw [hprod, integral_const_mul, integral_gaussian]
    have hsqrt : Real.sqrt (Real.pi / 2) ^ 2 = Real.pi / 2 := by
      rw [Real.sq_sqrt]
      positivity
    calc
      (2 / Real.pi) * Real.sqrt (Real.pi / 2) *
          Real.sqrt (Real.pi / 2) * midpointPiFiberBranchWeight x.1 =
        (2 / Real.pi) * Real.sqrt (Real.pi / 2) ^ 2 *
          midpointPiFiberBranchWeight x.1 := by ring
      _ = (2 / Real.pi) * (Real.pi / 2) *
          midpointPiFiberBranchWeight x.1 := by rw [hsqrt]
      _ = midpointPiFiberBranchWeight x.1 := by
        field_simp [Real.pi_ne_zero]
  have hkernelIntegral :
      (∫ xi : ℝ × ℝ,
        ((2 / Real.pi) * Real.exp (-2 * radiusSquared xi) *
          midpointPiFiberBranchWeight x.1) •
            (affineRadialTwist Real.pi x.1 - x.1) ∂volume) =
        midpointPiFiberBranchNumerator x.1 := by
    rw [integral_smul_const, hscalarKernelIntegral]
    rfl
  rw [hkernelIntegral] at hDCT
  have hepsilonLimit : Tendsto
      (fun epsilon : ℝ =>
        midpointRegularLocalSourceNumerator (epsilon ^ 2) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (midpointPiFiberBranchNumerator x.1)) := by
    apply hDCT.congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (midpointRegularLocalSourceNumerator_eq_rescaled hepsilon x).symm
  have hsqrt : Tendsto (fun c : ℝ => Real.sqrt c)
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : ContinuousAt (fun c : ℝ => Real.sqrt c) 0 :=
        Real.continuous_sqrt.continuousAt
      simpa [nhdsWithin] using hc.tendsto.mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact Real.sqrt_pos.2 hc
  have hcomp := hepsilonLimit.comp hsqrt
  apply hcomp.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  change midpointRegularLocalSourceNumerator (Real.sqrt c ^ 2) x =
    midpointRegularLocalSourceNumerator c x
  rw [Real.sq_sqrt hc.le]

end

end VPSP.RadialTwistMidpointRegularLocalNumerator

#print axioms VPSP.RadialTwistMidpointRegularLocalNumerator.midpointRegularLocalSourceNumerator_cov
#print axioms VPSP.RadialTwistMidpointRegularLocalNumerator.midpointRegularLocalSourceNumerator_eq_rescaled
#print axioms VPSP.RadialTwistMidpointRegularLocalNumerator.midpointRegularLocalSourceNumerator_tendsto

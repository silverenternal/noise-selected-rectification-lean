import Research.NoiseSelectedRectification.RadialTwistMidpointRegularLocalChart
import Research.NoiseSelectedRectification.PlanarEnergyNormBridge

/-!
# Local Laplace limit at an arbitrary regular midpoint root

This module rescales the exact local CoV identity from
`RadialTwistMidpointRegularLocalChart`.  The OU-contracted centre is retained
literally.  Its displacement from the zero-refresh chart is `O(epsilon^2)`,
so after the likelihood-scale change of variables it is `O(epsilon)`.
Dominated convergence then identifies the true local source integral with
the Gaussian-density/Jacobian branch weight.
-/

namespace VPSP.RadialTwistMidpointRegularLocalLaplace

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
open VPSP.TranslatedDilatedGaussianMass
open VPSP.TranslatedDilatedIntegral

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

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

private theorem radiusSquared_add_lower (u v : ℝ × ℝ) :
    radiusSquared u / 2 - radiusSquared v ≤ radiusSquared (u + v) := by
  unfold radiusSquared
  dsimp
  nlinarith [sq_nonneg (u.1 + 2 * v.1), sq_nonneg (u.2 + 2 * v.2)]

/-- The positive-refresh centre in fixed inverse-chart coordinates, divided
by the physical likelihood scale `epsilon`. -/
def midpointRegularRescaledCentre
    (x : midpointPiFiber) (epsilon : ℝ) (xi : ℝ × ℝ) : ℝ × ℝ :=
  epsilon⁻¹ •
    (ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
        ((midpointRegularLocalHomeomorph x).symm
          (((1, 0) : ℝ × ℝ) + epsilon • xi)) -
      ((1, 0) : ℝ × ℝ))

/-- The globally defined rescaled integrand.  The indicator is the exact
pullback of the fixed target chart under `y = (1,0) + epsilon xi`. -/
def midpointRegularRescaledIntegrand
    (x : midpointPiFiber) (epsilon : ℝ) (xi : ℝ × ℝ) : ℝ :=
  (xiBox (midpointRegularTargetRadius x / epsilon)).indicator
    (fun xi =>
      (2 / Real.pi) *
        Real.exp (-2 * radiusSquared
          (midpointRegularRescaledCentre x epsilon xi)) *
        midpointRegularChartAmplitude x
          (((1, 0) : ℝ × ℝ) + epsilon • xi)) xi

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

/-- Exact fixed-scale formula for the genuine local source integral. -/
theorem midpointRegularLocalSourceIntegral_eq_rescaled
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (x : midpointPiFiber) :
    midpointRegularLocalSourceIntegral (epsilon ^ 2) x =
      ∫ xi : ℝ × ℝ,
        midpointRegularRescaledIntegrand x epsilon xi ∂volume := by
  rw [midpointRegularLocalSourceIntegral_cov]
  rw [← localBox_scale_cancel hepsilon x]
  rw [integral_localBox_eq_smul _ hepsilon ((1, 0) : ℝ × ℝ)
    (midpointRegularTargetRadius x / epsilon)]
  rw [smul_eq_mul]
  rw [← integral_const_mul]
  rw [← integral_indicator (by
    exact measurableSet_Icc.prod measurableSet_Icc :
      MeasurableSet (xiBox (midpointRegularTargetRadius x / epsilon)))]
  apply integral_congr_ae
  filter_upwards with xi
  by_cases hxi : xi ∈ xiBox (midpointRegularTargetRadius x / epsilon)
  · rw [Set.indicator_of_mem hxi, midpointRegularRescaledIntegrand,
      Set.indicator_of_mem hxi]
    calc
      epsilon ^ 2 *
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
              (((1, 0) : ℝ × ℝ) + epsilon • xi) := by ring
      _ = _ := by
        rw [rescaled_kernel_identity hepsilon]
        rfl
  · simp [midpointRegularRescaledIntegrand, hxi]

theorem midpointRegularLocalHomeomorph_symm_target (x : midpointPiFiber) :
    (midpointRegularLocalHomeomorph x).symm ((1, 0) : ℝ × ℝ) = x.1 := by
  have hleft := (midpointRegularLocalHomeomorph x).left_inv
    (midpointRegularLocalHomeomorph_root_mem_source x)
  rw [midpointRegularLocalHomeomorph_coe, x.2] at hleft
  exact hleft

theorem midpointRegularChartAmplitude_target (x : midpointPiFiber) :
    midpointRegularChartAmplitude x ((1, 0) : ℝ × ℝ) =
      midpointPiFiberBranchWeight x.1 := by
  unfold midpointRegularChartAmplitude midpointPiFiberBranchWeight
  rw [midpointRegularLocalHomeomorph_symm_target]

private theorem continuousAt_midpointRegularChartAmplitude_of_target
    (x : midpointPiFiber) {y : ℝ × ℝ}
    (hy : y ∈ (midpointRegularLocalHomeomorph x).target)
    (hdet : (straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
      ((midpointRegularLocalHomeomorph x).symm y)).det ≠ 0) :
    ContinuousAt (midpointRegularChartAmplitude x) y := by
  have hinv : ContinuousAt (midpointRegularLocalHomeomorph x).symm y :=
    (midpointRegularLocalHomeomorph x).continuousAt_symm hy
  have hdensity : ContinuousAt
      (fun w => (standardGaussianDensity
        ((midpointRegularLocalHomeomorph x).symm w)).toReal) y := by
    rw [show (fun w => (standardGaussianDensity
        ((midpointRegularLocalHomeomorph x).symm w)).toReal) =
      fun w => (2 * Real.pi)⁻¹ * Real.exp
        (-(radiusSquared ((midpointRegularLocalHomeomorph x).symm w)) / 2) by
      funext w
      exact standardGaussianDensity_toReal_eq _]
    have hfst : ContinuousAt
        (fun w => ((midpointRegularLocalHomeomorph x).symm w).1) y :=
      continuous_fst.continuousAt.comp hinv
    have hsnd : ContinuousAt
        (fun w => ((midpointRegularLocalHomeomorph x).symm w).2) y :=
      continuous_snd.continuousAt.comp hinv
    unfold radiusSquared
    exact continuousAt_const.mul
      (Real.continuous_exp.continuousAt.comp
        (((hfst.pow 2).add (hsnd.pow 2)).neg.div_const 2))
  have hdetCont : ContinuousAt
      (fun w => (straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
        ((midpointRegularLocalHomeomorph x).symm w)).det) y := by
    rw [show (fun w => (straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
        ((midpointRegularLocalHomeomorph x).symm w)).det) =
      fun w => 1 + (1 / 2 : ℝ) * (1 - 1 / 2) *
        (affineJacobianTrace Real.pi
          ((midpointRegularLocalHomeomorph x).symm w) - 2) by
      funext w
      rw [straightInterpolationDerivative_det]]
    unfold affineJacobianTrace affineProfile radiusSquared
    fun_prop
  unfold midpointRegularChartAmplitude
  exact hdensity.div hdetCont.abs (abs_ne_zero.mpr hdet)

theorem continuousOn_midpointRegularChartAmplitude (x : midpointPiFiber) :
    ContinuousOn (midpointRegularChartAmplitude x)
      (localBox ((1, 0) : ℝ × ℝ) (midpointRegularTargetRadius x) 1) := by
  intro y hy
  exact (continuousAt_midpointRegularChartAmplitude_of_target x
    (midpointRegularTargetBox_subset x hy)
    (midpointRegularTargetBox_det_ne_zero x hy)).continuousWithinAt

/-- Both the inverse chart and its Jacobian amplitude have finite bounds on
the proof-selected compact target box.  These are derived quantitative
constants, not hypotheses of the Laplace theorem. -/
theorem exists_midpointRegularChartBounds (x : midpointPiFiber) :
    ∃ B M : ℝ, 0 ≤ B ∧ 0 ≤ M ∧
      (∀ y ∈ localBox ((1, 0) : ℝ × ℝ)
          (midpointRegularTargetRadius x) 1,
        ‖(midpointRegularLocalHomeomorph x).symm y‖ ≤ B) ∧
      (∀ y ∈ localBox ((1, 0) : ℝ × ℝ)
          (midpointRegularTargetRadius x) 1,
        ‖midpointRegularChartAmplitude x y‖ ≤ M) := by
  let K := localBox ((1, 0) : ℝ × ℝ) (midpointRegularTargetRadius x) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((midpointRegularLocalHomeomorph x).continuousOn_symm.mono
      (midpointRegularTargetBox_subset x))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_midpointRegularChartAmplitude x)
  refine ⟨max B 0, max M 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro y hy
    exact (hB y hy).trans (le_max_left _ _)
  · intro y hy
    exact (hM y hy).trans (le_max_left _ _)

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
    · have := (neg_abs_le xi.1)
      linarith [le_max_left |xi.1| |xi.2|]
    · have hcoord : |xi.1| < A :=
        (le_max_left |xi.1| |xi.2|).trans_lt (by dsimp [A]; linarith)
      exact (le_abs_self xi.1).trans (hcoord.trans hbound).le
  · constructor
    · have := (neg_abs_le xi.2)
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

/-- Quantitative local CoV/Laplace theorem at an arbitrary point of the
complete regular fibre.  The integral is the literal positive-refresh source
integral over the derived IFT chart. -/
theorem midpointRegularLocalSourceIntegral_tendsto
    (x : midpointPiFiber) :
    Tendsto (fun c : ℝ => midpointRegularLocalSourceIntegral c x)
      (𝓝[>] (0 : ℝ)) (𝓝 (midpointPiFiberBranchWeight x.1)) := by
  -- Work first with the physical standard deviation `epsilon`, so the
  -- target dilation and the Gaussian height cancel exactly.
  obtain ⟨B, M, hB0, hM0, hB, hM⟩ := exists_midpointRegularChartBounds x
  let bound : ℝ × ℝ → ℝ := fun xi =>
    ((2 / Real.pi) * M * Real.exp (B ^ 2)) *
      Real.exp (-radiusSquared xi)
  have hboundInt : Integrable bound volume :=
    integrable_planar_exp_neg_radiusSquared.const_mul _
  have hmeas : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (midpointRegularRescaledIntegrand x epsilon) volume := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hepsilon
    let Q := xiBox (midpointRegularTargetRadius x / epsilon)
    have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    change AEStronglyMeasurable
      (Q.indicator (fun xi : ℝ × ℝ =>
        (2 / Real.pi) * Real.exp (-2 * radiusSquared
          (midpointRegularRescaledCentre x epsilon xi)) *
        midpointRegularChartAmplitude x
          (((1, 0) : ℝ × ℝ) + epsilon • xi))) volume
    rw [aestronglyMeasurable_indicator_iff hQ]
    have hmap : ContinuousOn
        (fun xi : ℝ × ℝ =>
          ((1, 0) : ℝ × ℝ) + epsilon • xi) Q := by fun_prop
    have hmaps : MapsTo
        (fun xi : ℝ × ℝ => ((1, 0) : ℝ × ℝ) + epsilon • xi)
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
    exact ((continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hrad))).mul hamp).aemeasurable hQ |>.aestronglyMeasurable
  have hdom : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      ∀ᵐ xi ∂volume,
        ‖midpointRegularRescaledIntegrand x epsilon xi‖ ≤ bound xi := by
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
      have hshiftNorm : ‖
          (epsilon⁻¹ * ((1 - (1 / 2 : ℝ)) *
            (ouRetainedScale (epsilon ^ 2) - 1))) •
            ((midpointRegularLocalHomeomorph x).symm
              (((1, 0) : ℝ × ℝ) + epsilon • xi))‖ ≤ B / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul
          (midpoint_shift_coefficient_bound hepsilon)
          (hB _ hy) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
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
      rw [midpointRegularRescaledIntegrand, Set.indicator_of_mem hxi]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi),
        abs_of_pos (Real.exp_pos _), bound]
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
    · rw [midpointRegularRescaledIntegrand, Set.indicator_of_notMem hxi, norm_zero]
      unfold bound
      positivity
  have hpoint : ∀ᵐ xi ∂volume,
      Tendsto (fun epsilon : ℝ => midpointRegularRescaledIntegrand x epsilon xi)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 / Real.pi) * Real.exp (-2 * radiusSquared xi) *
          midpointPiFiberBranchWeight x.1)) := by
    filter_upwards with xi
    have hmem := eventually_mem_rescaled_box x xi
    have hyT : Tendsto
        (fun epsilon : ℝ => ((1, 0) : ℝ × ℝ) + epsilon • xi)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1, 0) : ℝ × ℝ)) := by
      have he : Tendsto (fun epsilon : ℝ => epsilon)
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left inf_le_left
      simpa using tendsto_const_nhds.add (he.smul_const xi)
    have hamp : Tendsto
        (fun epsilon : ℝ => midpointRegularChartAmplitude x
          (((1, 0) : ℝ × ℝ) + epsilon • xi))
        (𝓝[>] (0 : ℝ))
        (𝓝 (midpointPiFiberBranchWeight x.1)) := by
      rw [← midpointRegularChartAmplitude_target]
      exact (continuousAt_midpointRegularChartAmplitude_of_target x
        (midpointRegularLocalHomeomorph_target_mem x)
        (by simpa [midpointRegularLocalHomeomorph_symm_target] using
          midpointPiFiber_det_ne_zero x.2)).tendsto.comp hyT
    have hcentre : Tendsto
        (fun epsilon : ℝ => midpointRegularRescaledCentre x epsilon xi)
        (𝓝[>] (0 : ℝ)) (𝓝 xi) := by
      have hcoef : Tendsto
          (fun epsilon : ℝ => epsilon⁻¹ * ((1 - (1 / 2 : ℝ)) *
            (ouRetainedScale (epsilon ^ 2) - 1)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        -- The rationalized coefficient is `O(epsilon)`.
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        apply squeeze_zero'
        · filter_upwards with epsilon
          exact norm_nonneg _
        · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
            with epsilon hepsilon
          have hsharp := midpoint_shift_coefficient_le_epsilon_half hepsilon
          simpa [Real.norm_eq_abs] using hsharp
        · have he : Tendsto (fun epsilon : ℝ => epsilon)
              (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_id.mono_left inf_le_left
          simpa using he.div_const (2 : ℝ)
      have hinvT : Tendsto
          (fun epsilon : ℝ => (midpointRegularLocalHomeomorph x).symm
            (((1, 0) : ℝ × ℝ) + epsilon • xi))
          (𝓝[>] (0 : ℝ)) (𝓝 x.1) := by
        rw [← midpointRegularLocalHomeomorph_symm_target x]
        exact ((midpointRegularLocalHomeomorph x).continuousAt_symm
          (midpointRegularLocalHomeomorph_target_mem x)).tendsto.comp hyT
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
    have hprod : Tendsto
        (fun epsilon : ℝ =>
          (2 / Real.pi) * Real.exp (-2 * radiusSquared
            (midpointRegularRescaledCentre x epsilon xi)) *
              midpointRegularChartAmplitude x
                (((1, 0) : ℝ × ℝ) + epsilon • xi))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 / Real.pi) * Real.exp (-2 * radiusSquared xi) *
          midpointPiFiberBranchWeight x.1)) :=
      (hconst.mul hgauss).mul hamp
    apply hprod.congr'
    filter_upwards [hmem] with epsilon hxi
    rw [midpointRegularRescaledIntegrand, Set.indicator_of_mem hxi]
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    bound hmeas hdom hboundInt hpoint
  have hkernelIntegral :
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
    rw [Measure.volume_eq_prod]
    rw [integral_mul_const]
    have hprod := integral_prod_mul (μ := volume) (ν := volume)
      (fun u : ℝ => (2 / Real.pi) * Real.exp (-2 * u ^ 2))
      (fun v : ℝ => Real.exp (-2 * v ^ 2))
    rw [hprod]
    rw [integral_const_mul]
    rw [integral_gaussian]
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
  rw [hkernelIntegral] at hDCT
  have hepsilonLimit : Tendsto
      (fun epsilon : ℝ => midpointRegularLocalSourceIntegral (epsilon ^ 2) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (midpointPiFiberBranchWeight x.1)) := by
    apply hDCT.congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (midpointRegularLocalSourceIntegral_eq_rescaled hepsilon x).symm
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
  change midpointRegularLocalSourceIntegral (Real.sqrt c ^ 2) x =
    midpointRegularLocalSourceIntegral c x
  rw [Real.sq_sqrt hc.le]

end

end VPSP.RadialTwistMidpointRegularLocalLaplace

#print axioms VPSP.RadialTwistMidpointRegularLocalLaplace.midpointRegularLocalSourceIntegral_eq_rescaled
#print axioms VPSP.RadialTwistMidpointRegularLocalLaplace.exists_midpointRegularChartBounds
#print axioms VPSP.RadialTwistMidpointRegularLocalLaplace.midpointRegularLocalSourceIntegral_tendsto

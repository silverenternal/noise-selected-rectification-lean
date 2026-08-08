import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Research.NoiseSelectedRectification.RadialTwistBalancedPhaseGeometry
import Research.NoiseSelectedRectification.RadialTwistPositiveNoisePosterior

/-!
# Positive-measure angular likelihood retention near balanced radial branches

At a fixed source radius, rotation equivariance turns the source angle into a
full target circle.  This file proves the exact angular mismatch formula and a
pointwise lower likelihood on every arc whose quadratic angular cost is at
most one posterior variance.  It deliberately does not replace the arc by a
single measure-zero aligned ray.
-/

namespace VPSP.RadialTwistBalancedAngularRetention

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistPositiveNoisePosterior

noncomputable section

/-- Euclidean squared mismatch between a canonical target of radius `rho` and
a centre of radius `s` with angular mismatch `psi`. -/
def angularRadialMismatchSq (rho s psi : ℝ) : ℝ :=
  radiusSquared ((rho, 0) - rotate psi (s, 0))

theorem angularRadialMismatchSq_formula (rho s psi : ℝ) :
    angularRadialMismatchSq rho s psi =
      (rho - s) ^ 2 + 2 * rho * s * (1 - Real.cos psi) := by
  unfold angularRadialMismatchSq radiusSquared rotate
  dsimp
  ring_nf
  linear_combination s ^ 2 * (Real.sin_sq_add_cos_sq psi)

/-- Global quadratic upper bound for angular mismatch; no small-angle
assumption is needed. -/
theorem two_mul_one_sub_cos_le_sq (psi : ℝ) :
    2 * (1 - Real.cos psi) ≤ psi ^ 2 := by
  have hsin := Real.abs_sin_le_abs (x := psi / 2)
  have hsq : Real.sin (psi / 2) ^ 2 ≤ (psi / 2) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hsin
  have hcos := Real.cos_two_mul (psi / 2)
  have hcircle := Real.sin_sq_add_cos_sq (psi / 2)
  have htwo : 2 * (psi / 2) = psi := by ring
  rw [htwo] at hcos
  have hid : 1 - Real.cos psi = 2 * Real.sin (psi / 2) ^ 2 := by
    nlinarith
  rw [hid]
  nlinarith

theorem angularRadialMismatchSq_le
    {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) (psi : ℝ) :
    angularRadialMismatchSq rho s psi ≤
      (rho - s) ^ 2 + rho * s * psi ^ 2 := by
  rw [angularRadialMismatchSq_formula]
  have hcos := two_mul_one_sub_cos_le_sq psi
  nlinarith [mul_nonneg hrho hs]

/-- If an angular arc spends at most one variance, the actual Gaussian
likelihood loses at most the explicit factor represented by adding `v` to the
radial squared mismatch. -/
theorem additiveGaussianKernelReal_angular_arc_lower
    {v rho s psi : ℝ} (hv : 0 < v) (hrho : 0 ≤ rho) (hs : 0 ≤ s)
    (harc : rho * s * psi ^ 2 ≤ v) :
    (2 * Real.pi * v)⁻¹ *
        Real.exp (-((rho - s) ^ 2 + v) / (2 * v)) ≤
      additiveGaussianKernelReal v (rotate psi (s, 0)) (rho, 0) := by
  have hmismatch :
      angularRadialMismatchSq rho s psi ≤ (rho - s) ^ 2 + v :=
    (angularRadialMismatchSq_le hrho hs psi).trans
      (add_le_add (le_refl _) harc)
  unfold additiveGaussianKernelReal
  change (2 * Real.pi * v)⁻¹ *
      Real.exp (-((rho - s) ^ 2 + v) / (2 * v)) ≤
    (2 * Real.pi * v)⁻¹ *
      Real.exp (-angularRadialMismatchSq rho s psi / (2 * v))
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (by positivity)).le
  rw [Real.exp_le_exp]
  have hv2 : 0 < 2 * v := by positivity
  exact (div_le_div_iff_of_pos_right hv2).2 (neg_le_neg hmismatch)

/-- Integrated positive-width angular retention.  This is the actual
Lebesgue integral over an arc, not evaluation at a measure-zero aligned ray. -/
theorem angular_arc_integral_kernel_lower
    {v rho s omega : ℝ} (hv : 0 < v) (hrho : 0 ≤ rho) (hs : 0 ≤ s)
    (homega : 0 ≤ omega) (harc : rho * s * omega ^ 2 ≤ v) :
    2 * omega *
        ((2 * Real.pi * v)⁻¹ *
          Real.exp (-((rho - s) ^ 2 + v) / (2 * v))) ≤
      ∫ psi : ℝ in -omega..omega,
        additiveGaussianKernelReal v (rotate psi (s, 0)) (rho, 0) := by
  let L := (2 * Real.pi * v)⁻¹ *
    Real.exp (-((rho - s) ^ 2 + v) / (2 * v))
  have hconst : IntervalIntegrable (fun _psi : ℝ => L) volume (-omega) omega :=
    intervalIntegrable_const
  have hkernel : IntervalIntegrable
      (fun psi : ℝ => additiveGaussianKernelReal v
        (rotate psi (s, 0)) (rho, 0)) volume (-omega) omega := by
    apply Continuous.intervalIntegrable
    unfold additiveGaussianKernelReal radiusSquared rotate
    fun_prop
  have hpoint : ∀ psi ∈ Set.Icc (-omega) omega, L ≤
      additiveGaussianKernelReal v (rotate psi (s, 0)) (rho, 0) := by
    intro psi hpsi
    have hab : |psi| ≤ omega := (abs_le).2 hpsi
    have hsq : psi ^ 2 ≤ omega ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) homega).2 hab
    have hcost : rho * s * psi ^ 2 ≤ v := by
      exact (mul_le_mul_of_nonneg_left hsq (mul_nonneg hrho hs)).trans harc
    exact additiveGaussianKernelReal_angular_arc_lower hv hrho hs hcost
  have hmono := intervalIntegral.integral_mono_on
    (by linarith : -omega ≤ omega) hconst hkernel hpoint
  have hconstEval : (∫ _psi : ℝ in -omega..omega, L) = 2 * omega * L := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hconstEval] at hmono
  exact hmono

/-- Canonical positive angular width at exact radial match.  Its polynomial
decay in the target radius is the angular factor retained by the balanced
denominator argument. -/
def balancedMatchedAngularWidth (c rho : ℝ) : ℝ :=
  Real.sqrt (ouPosteriorVariance c (contractedBalanceTime c)) / (1 + rho)

theorem balancedMatchedAngularWidth_pos
    {c rho : ℝ} (hc : 0 < c) (hc1 : c < 1) (hrho : 0 ≤ rho) :
    0 < balancedMatchedAngularWidth c rho := by
  unfold balancedMatchedAngularWidth
  exact div_pos (Real.sqrt_pos.2
    (ouPosteriorVariance_pos hc
      (contractedBalanceTime_lt_one hc.le hc1))) (by linarith)

theorem balancedMatchedAngularWidth_cost_le_variance
    {c rho : ℝ} (hc : 0 < c) (hc1 : c < 1) (hrho : 0 ≤ rho) :
    rho * rho * balancedMatchedAngularWidth c rho ^ 2 ≤
      ouPosteriorVariance c (contractedBalanceTime c) := by
  let v := ouPosteriorVariance c (contractedBalanceTime c)
  have hv : 0 < v := ouPosteriorVariance_pos hc
    (contractedBalanceTime_lt_one hc.le hc1)
  have hden : 0 < 1 + rho := by linarith
  have hsqrt : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hratio : rho ^ 2 ≤ (1 + rho) ^ 2 := by nlinarith
  have hdiv : rho ^ 2 / (1 + rho) ^ 2 ≤ 1 := by
    exact (div_le_one (sq_pos_of_pos hden)).2 hratio
  dsimp [balancedMatchedAngularWidth, v] at *
  rw [div_pow, hsqrt]
  calc
    rho * rho * (v / (1 + rho) ^ 2) =
        v * (rho ^ 2 / (1 + rho) ^ 2) := by ring
    _ ≤ v * 1 := mul_le_mul_of_nonneg_left hdiv hv.le
    _ = v := mul_one v

/-- At an exact radial match, a canonical positive-width arc retains an
explicit fraction of the actual likelihood. -/
theorem balanced_matched_arc_integral_kernel_lower
    {c rho : ℝ} (hc : 0 < c) (hc1 : c < 1) (hrho : 0 ≤ rho) :
    2 * balancedMatchedAngularWidth c rho *
        ((2 * Real.pi *
          ouPosteriorVariance c (contractedBalanceTime c))⁻¹ *
          Real.exp (-1 / 2)) ≤
      ∫ psi : ℝ in
          -balancedMatchedAngularWidth c rho..
            balancedMatchedAngularWidth c rho,
        additiveGaussianKernelReal
          (ouPosteriorVariance c (contractedBalanceTime c))
          (rotate psi (rho, 0)) (rho, 0) := by
  have hv := ouPosteriorVariance_pos hc
    (contractedBalanceTime_lt_one hc.le hc1)
  have hbase := angular_arc_integral_kernel_lower
    hv hrho hrho (balancedMatchedAngularWidth_pos hc hc1 hrho).le
    (balancedMatchedAngularWidth_cost_le_variance hc hc1 hrho)
  have hexponent :
      -((rho - rho) ^ 2 +
          ouPosteriorVariance c (contractedBalanceTime c)) /
          (2 * ouPosteriorVariance c (contractedBalanceTime c)) =
        -1 / 2 := by
    field_simp [ne_of_gt hv]
    ring
  rw [hexponent] at hbase
  exact hbase

end

end VPSP.RadialTwistBalancedAngularRetention

#print axioms VPSP.RadialTwistBalancedAngularRetention.angularRadialMismatchSq_formula
#print axioms VPSP.RadialTwistBalancedAngularRetention.two_mul_one_sub_cos_le_sq
#print axioms VPSP.RadialTwistBalancedAngularRetention.additiveGaussianKernelReal_angular_arc_lower
#print axioms VPSP.RadialTwistBalancedAngularRetention.angular_arc_integral_kernel_lower
#print axioms VPSP.RadialTwistBalancedAngularRetention.balanced_matched_arc_integral_kernel_lower

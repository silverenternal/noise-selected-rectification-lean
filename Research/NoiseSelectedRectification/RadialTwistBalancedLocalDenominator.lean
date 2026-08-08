import Research.NoiseSelectedRectification.RadialTwistBalancedRadialPreimage
import Research.NoiseSelectedRectification.RadialTwistOUContractedLocalDenominator

/-!
# Actual local posterior denominator at contracted balance

This file feeds the phase-selected exact-balance preimage into a fresh local
mass bound.  It does not use the off-balance inverse budget, which is singular
here.  The target degradation remains explicit through the quadratic
phase-selected source-radius budget.
-/

namespace VPSP.RadialTwistBalancedLocalDenominator

open Set MeasureTheory
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistOUContractedLocalDenominator
open VPSP.RadialTwistBalancedRadialPreimage
open VPSP.PosteriorSeparationGate
open VPSP.TranslatedDilatedGaussianMass
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

def balancedPreimageRadiusBudget (κ c : ℝ) (z : ℝ × ℝ) : ℝ :=
  4 + radiusSquared z / (4 * contractedBalanceTime c ^ 2) +
    3 * Real.pi / κ

def balancedTargetLocalScale (κ c : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 + |(1 - contractedBalanceTime c) * ouRetainedScale c| +
    |contractedBalanceTime c| *
      (2 + 12 * |κ| * (1 + balancedPreimageRadiusBudget κ c z))

def balancedTargetSourceScale (κ c eta : ℝ) (z : ℝ × ℝ) : ℝ :=
  min 1 (eta / balancedTargetLocalScale κ c z)

theorem balancedPreimageRadiusBudget_pos
    {κ c : ℝ} (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (z : ℝ × ℝ) :
    0 < balancedPreimageRadiusBudget κ c z := by
  have ht := contractedBalanceTime_pos hc0 hc1
  unfold balancedPreimageRadiusBudget
  have hz : 0 ≤ radiusSquared z := by unfold radiusSquared; positivity
  positivity

theorem balancedTargetLocalScale_pos
    {κ c : ℝ} (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (z : ℝ × ℝ) :
    0 < balancedTargetLocalScale κ c z := by
  have hB := balancedPreimageRadiusBudget_pos hκ hc0 hc1 z
  unfold balancedTargetLocalScale
  positivity

theorem balancedTargetSourceScale_pos
    {κ c eta : ℝ} (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < balancedTargetSourceScale κ c eta z := by
  unfold balancedTargetSourceScale
  exact lt_min (by norm_num)
    (div_pos heta (balancedTargetLocalScale_pos hκ hc0 hc1 z))

theorem contractedLocalScale_le_balancedTargetLocalScale
    {κ c : ℝ} {x0 z : ℝ × ℝ}
    (hx0 : radiusSquared x0 ≤ balancedPreimageRadiusBudget κ c z) :
    contractedLocalScale κ c (contractedBalanceTime c) x0 ≤
      balancedTargetLocalScale κ c z := by
  unfold contractedLocalScale localTwistScale balancedTargetLocalScale
  have hκ0 : 0 ≤ 12 * |κ| := by positivity
  have hinner :
      2 + 12 * |κ| * (1 + radiusSquared x0) ≤
        2 + 12 * |κ| * (1 + balancedPreimageRadiusBudget κ c z) := by
    gcongr
  gcongr

theorem balancedLocalBox_maps_to_likelihood_ball
    {κ c eta : ℝ} {x0 z y : ℝ × ℝ}
    (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (heta : 0 < eta)
    (hroot : ouContractedInterpolation κ c (contractedBalanceTime c) x0 = z)
    (hx0 : radiusSquared x0 ≤ balancedPreimageRadiusBudget κ c z)
    (hy : y ∈ localBox x0 (balancedTargetSourceScale κ c eta z) 1) :
    ‖ouContractedInterpolation κ c (contractedBalanceTime c) y - z‖ ≤ eta := by
  let d := balancedTargetSourceScale κ c eta z
  let Lx := contractedLocalScale κ c (contractedBalanceTime c) x0
  let Lz := balancedTargetLocalScale κ c z
  have hd1 : d ≤ 1 := min_le_left _ _
  have hLx : 0 ≤ Lx := (contractedLocalScale_pos _ _ _ _).le
  have hLxz : Lx ≤ Lz := by
    simpa [Lx, Lz] using contractedLocalScale_le_balancedTargetLocalScale hx0
  have hdL : d * Lz ≤ eta := by
    have hLz : 0 < Lz := by
      simpa [Lz] using balancedTargetLocalScale_pos hκ hc0 hc1 z
    have hd : d ≤ eta / Lz := min_le_right _ _
    calc
      d * Lz ≤ (eta / Lz) * Lz := mul_le_mul_of_nonneg_right hd hLz.le
      _ = eta := by field_simp [ne_of_gt hLz]
  have hyd : ‖y - x0‖ ≤ d := by
    rcases (mem_localBox_iff.mp hy) with ⟨h1l, h1u, h2l, h2u⟩
    have hd0 : 0 ≤ d := by
      simpa [d] using (balancedTargetSourceScale_pos hκ hc0 hc1 heta z).le
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    constructor <;> simp only [Prod.fst_sub, Prod.snd_sub] <;>
      rw [abs_le] <;> constructor <;> dsimp [d] at * <;> nlinarith
  rw [← hroot]
  have hlip := ouContractedInterpolation_local_lipschitz
    (κ := κ) (c := c) (t := contractedBalanceTime c)
      (x0 := x0) (y := y) (hyd.trans hd1)
  calc
    ‖ouContractedInterpolation κ c (contractedBalanceTime c) y -
        ouContractedInterpolation κ c (contractedBalanceTime c) x0‖ ≤
      Lx * ‖y - x0‖ := by simpa [Lx] using hlip
    _ ≤ Lx * d := mul_le_mul_of_nonneg_left hyd hLx
    _ ≤ Lz * d := mul_le_mul_of_nonneg_right hLxz
      (balancedTargetSourceScale_pos hκ hc0 hc1 heta z).le
    _ = d * Lz := mul_comm _ _
    _ ≤ eta := hdL

theorem radiusSquared_balanced_target_sub_center_le
    {κ c eta : ℝ} {x0 z y : ℝ × ℝ}
    (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (heta : 0 < eta)
    (hroot : ouContractedInterpolation κ c (contractedBalanceTime c) x0 = z)
    (hx0 : radiusSquared x0 ≤ balancedPreimageRadiusBudget κ c z)
    (hy : y ∈ localBox x0 (balancedTargetSourceScale κ c eta z) 1) :
    radiusSquared
        (z - ouContractedInterpolation κ c (contractedBalanceTime c) y) ≤
      2 * eta ^ 2 := by
  have hnorm := balancedLocalBox_maps_to_likelihood_ball
    hκ hc0 hc1 heta hroot hx0 hy
  have henergy := radiusSquared_le_two_productNormSq
    (ouContractedInterpolation κ c (contractedBalanceTime c) y - z)
  have hsq : ‖ouContractedInterpolation κ c (contractedBalanceTime c) y - z‖ ^ 2 ≤
      eta ^ 2 := (sq_le_sq₀ (norm_nonneg _) heta.le).2 hnorm
  have hrev : radiusSquared
      (z - ouContractedInterpolation κ c (contractedBalanceTime c) y) =
      radiusSquared
        (ouContractedInterpolation κ c (contractedBalanceTime c) y - z) := by
    unfold radiusSquared
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hrev]
  exact henergy.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))

def balancedTargetDenominatorLower
    (κ c eta : ℝ) (z : ℝ × ℝ) : ENNReal :=
  nearbyKernelLowerBound c (contractedBalanceTime c) (2 * eta ^ 2) *
    (localGaussianDensityLower
      (balancedPreimageRadiusBudget κ c z)
      (balancedTargetSourceScale κ c eta z) 1 *
      ENNReal.ofReal (4 * balancedTargetSourceScale κ c eta z ^ 2))

/-- Actual posterior denominator lower bound at exact balance, built from the
phase-selected preimage and its nonzero source neighbourhood. -/
theorem balancedTargetDenominatorLower_le
    {κ c eta : ℝ} (hκ : 0 < κ) (hc0 : 0 < c) (hc1 : c < 1)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    balancedTargetDenominatorLower κ c eta z ≤
      posteriorDenominator κ c (contractedBalanceTime c) z := by
  have hc0' : 0 ≤ c := hc0.le
  obtain ⟨x0, hroot, hx0lt⟩ :=
    exists_balanced_vector_preimage_with_quadratic_budget hκ hc0' hc1 z
  have hx0 : radiusSquared x0 ≤ balancedPreimageRadiusBudget κ c z := hx0lt.le
  let d := balancedTargetSourceScale κ c eta z
  let s := localBox x0 d 1
  have hd : 0 < d := by
    simpa [d] using balancedTargetSourceScale_pos hκ hc0' hc1 heta z
  have hmass := (standardGaussianMeasure_localBox_bounds
    (x0 := x0) (ε := d) (R := 1)
    (B0 := balancedPreimageRadiusBudget κ c z) hd (by norm_num) hx0).1
  have hkernel : nearbyKernelLowerBound c (contractedBalanceTime c)
      (2 * eta ^ 2) * standardGaussianMeasure s ≤
      posteriorDenominator κ c (contractedBalanceTime c) z := by
    apply local_mass_mul_kernelLower_le_posteriorDenominator z
      (measurableSet_localBox x0 d 1)
    intro y hy
    apply nearbyKernelLowerBound_le_posteriorAdditiveKernel hc0
      (contractedBalanceTime_lt_one hc0' hc1)
    apply radiusSquared_balanced_target_sub_center_le
      hκ hc0' hc1 heta hroot hx0
    simpa [s, d] using hy
  unfold balancedTargetDenominatorLower
  change nearbyKernelLowerBound c (contractedBalanceTime c) (2 * eta ^ 2) *
      (localGaussianDensityLower (balancedPreimageRadiusBudget κ c z) d 1 *
        ENNReal.ofReal (4 * d ^ 2)) ≤ _
  have hmass' :
      localGaussianDensityLower (balancedPreimageRadiusBudget κ c z) d 1 *
          ENNReal.ofReal (4 * d ^ 2) ≤ standardGaussianMeasure s := by
    simpa [s] using hmass
  exact (mul_le_mul_right hmass' _).trans hkernel

theorem balancedTargetDenominatorLower_pos
    {κ c eta : ℝ} (hκ : 0 < κ) (hc0 : 0 < c) (hc1 : c < 1)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < balancedTargetDenominatorLower κ c eta z := by
  have hd := balancedTargetSourceScale_pos hκ hc0.le hc1 heta z
  have ht := contractedBalanceTime_lt_one hc0.le hc1
  unfold balancedTargetDenominatorLower nearbyKernelLowerBound
    localGaussianDensityLower
  rw [ENNReal.mul_pos_iff, ENNReal.mul_pos_iff]
  constructor
  · rw [ENNReal.ofReal_pos]
    exact posteriorKernelReal_pos hc0 ht
  constructor
  · rw [ENNReal.ofReal_pos]
    exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
      (Real.exp_pos _)
  · rw [ENNReal.ofReal_pos]
    nlinarith

theorem balancedTargetDenominatorLower_ne_top
    (κ c eta : ℝ) (z : ℝ × ℝ) :
    balancedTargetDenominatorLower κ c eta z ≠ ∞ := by
  unfold balancedTargetDenominatorLower nearbyKernelLowerBound
    localGaussianDensityLower
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem balancedTargetDenominatorLower_toReal_pos
    {κ c eta : ℝ} (hκ : 0 < κ) (hc0 : 0 < c) (hc1 : c < 1)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < (balancedTargetDenominatorLower κ c eta z).toReal := by
  exact ENNReal.toReal_pos
    (ne_of_gt (balancedTargetDenominatorLower_pos hκ hc0 hc1 heta z))
    (balancedTargetDenominatorLower_ne_top κ c eta z)

theorem balancedTargetDenominatorLower_toReal_le
    {κ c eta : ℝ} (hκ : 0 < κ) (hc0 : 0 < c) (hc1 : c < 1)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    (balancedTargetDenominatorLower κ c eta z).toReal ≤
      posteriorDenominatorReal κ c (contractedBalanceTime c) z := by
  unfold posteriorDenominatorReal
  exact ENNReal.toReal_mono
    (ne_of_lt (posteriorDenominator_lt_top hc0
      (contractedBalanceTime_lt_one hc0.le hc1) z))
    (balancedTargetDenominatorLower_le hκ hc0 hc1 heta z)

end

end VPSP.RadialTwistBalancedLocalDenominator

#print axioms VPSP.RadialTwistBalancedLocalDenominator.balancedLocalBox_maps_to_likelihood_ball
#print axioms VPSP.RadialTwistBalancedLocalDenominator.balancedTargetDenominatorLower_le
#print axioms VPSP.RadialTwistBalancedLocalDenominator.balancedTargetDenominatorLower_toReal_le

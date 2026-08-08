import Research.NoiseSelectedRectification.RadialTwistNearBalancePreimage

/-!
# Fresh actual-time denominator in the near-balance transition regime

Unlike the first CM3 strip denominator, this construction does not transport
an exact-balance preimage in time.  It selects a genuine preimage at the
actual time, bounds its radius quadratically in the target, and builds a fresh
Gaussian source box around that point.
-/

namespace VPSP.RadialTwistNearBalanceDenominator

open Set MeasureTheory
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedLocalDenominator
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistNearBalancePreimage
open VPSP.PosteriorSeparationGate
open VPSP.TranslatedDilatedGaussianMass
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

def nearBalancePreimageRadiusBudget (kappa c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  4 + radiusSquared z / (contractedIdentityCoefficient c t + t) ^ 2 +
    3 * Real.pi / kappa

def nearBalanceTargetLocalScale (kappa c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 + |(1 - t) * ouRetainedScale c| +
    |t| * (2 + 12 * |kappa| * (1 +
      nearBalancePreimageRadiusBudget kappa c t z))

def nearBalanceTargetSourceScale
    (kappa c t eta : ℝ) (z : ℝ × ℝ) : ℝ :=
  min 1 (eta / nearBalanceTargetLocalScale kappa c t z)

def nearBalanceDenominatorLower
    (kappa c t eta : ℝ) (z : ℝ × ℝ) : ENNReal :=
  nearbyKernelLowerBound c t (2 * eta ^ 2) *
    (localGaussianDensityLower
      (nearBalancePreimageRadiusBudget kappa c t z)
      (nearBalanceTargetSourceScale kappa c t eta z) 1 *
      ENNReal.ofReal (4 * nearBalanceTargetSourceScale kappa c t eta z ^ 2))

theorem nearBalancePreimageRadiusBudget_pos
    {kappa c t : ℝ} (hkappa : 0 < kappa)
    (hphase : 0 < contractedIdentityCoefficient c t + t)
    (z : ℝ × ℝ) :
    0 < nearBalancePreimageRadiusBudget kappa c t z := by
  unfold nearBalancePreimageRadiusBudget
  have hz : 0 ≤ radiusSquared z := by unfold radiusSquared; positivity
  positivity

theorem nearBalanceTargetLocalScale_pos
    {kappa c t : ℝ} (hkappa : 0 < kappa)
    (hphase : 0 < contractedIdentityCoefficient c t + t)
    (z : ℝ × ℝ) :
    0 < nearBalanceTargetLocalScale kappa c t z := by
  have hB := nearBalancePreimageRadiusBudget_pos hkappa hphase z
  unfold nearBalanceTargetLocalScale
  positivity

theorem nearBalanceTargetSourceScale_pos
    {kappa c t eta : ℝ} (hkappa : 0 < kappa)
    (hphase : 0 < contractedIdentityCoefficient c t + t)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < nearBalanceTargetSourceScale kappa c t eta z := by
  unfold nearBalanceTargetSourceScale
  exact lt_min (by norm_num) (div_pos heta
    (nearBalanceTargetLocalScale_pos hkappa hphase z))

theorem contractedLocalScale_le_nearBalanceTargetLocalScale
    {kappa c t : ℝ} {x0 z : ℝ × ℝ}
    (hx0 : radiusSquared x0 ≤
      nearBalancePreimageRadiusBudget kappa c t z) :
    contractedLocalScale kappa c t x0 ≤
      nearBalanceTargetLocalScale kappa c t z := by
  unfold contractedLocalScale localTwistScale nearBalanceTargetLocalScale
  have hinner : 2 + 12 * |kappa| * (1 + radiusSquared x0) ≤
      2 + 12 * |kappa| *
        (1 + nearBalancePreimageRadiusBudget kappa c t z) := by
    gcongr
  gcongr

theorem nearBalanceLocalBox_maps_to_likelihood_ball
    {kappa c t eta : ℝ} {x0 z y : ℝ × ℝ}
    (hkappa : 0 < kappa)
    (hphase : 0 < contractedIdentityCoefficient c t + t)
    (heta : 0 < eta)
    (hroot : ouContractedInterpolation kappa c t x0 = z)
    (hx0 : radiusSquared x0 ≤
      nearBalancePreimageRadiusBudget kappa c t z)
    (hy : y ∈ localBox x0 (nearBalanceTargetSourceScale kappa c t eta z) 1) :
    ‖ouContractedInterpolation kappa c t y - z‖ ≤ eta := by
  let d := nearBalanceTargetSourceScale kappa c t eta z
  let Lx := contractedLocalScale kappa c t x0
  let Lz := nearBalanceTargetLocalScale kappa c t z
  have hd1 : d ≤ 1 := min_le_left _ _
  have hLx : 0 ≤ Lx := (contractedLocalScale_pos _ _ _ _).le
  have hLxz : Lx ≤ Lz := by
    simpa [Lx, Lz] using contractedLocalScale_le_nearBalanceTargetLocalScale hx0
  have hdL : d * Lz ≤ eta := by
    have hLz : 0 < Lz := by
      simpa [Lz] using nearBalanceTargetLocalScale_pos hkappa hphase z
    have hd : d ≤ eta / Lz := min_le_right _ _
    calc
      d * Lz ≤ (eta / Lz) * Lz := mul_le_mul_of_nonneg_right hd hLz.le
      _ = eta := by field_simp [ne_of_gt hLz]
  have hyd : ‖y - x0‖ ≤ d := by
    rcases (mem_localBox_iff.mp hy) with ⟨h1l, h1u, h2l, h2u⟩
    have hd0 : 0 ≤ d := by
      simpa [d] using (nearBalanceTargetSourceScale_pos
        hkappa hphase heta z).le
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    constructor <;> simp only [Prod.fst_sub, Prod.snd_sub] <;>
      rw [abs_le] <;> constructor <;> dsimp [d] at * <;> nlinarith
  rw [← hroot]
  have hlip := ouContractedInterpolation_local_lipschitz
    (κ := kappa) (c := c) (t := t) (x0 := x0) (y := y) (hyd.trans hd1)
  calc
    ‖ouContractedInterpolation kappa c t y -
        ouContractedInterpolation kappa c t x0‖ ≤ Lx * ‖y - x0‖ := by
      simpa [Lx] using hlip
    _ ≤ Lx * d := mul_le_mul_of_nonneg_left hyd hLx
    _ ≤ Lz * d := mul_le_mul_of_nonneg_right hLxz
      (nearBalanceTargetSourceScale_pos hkappa hphase heta z).le
    _ = d * Lz := mul_comm _ _
    _ ≤ eta := hdL

theorem nearBalance_radiusSquared_target_sub_center_le
    {kappa c t eta : ℝ} {x0 z y : ℝ × ℝ}
    (hkappa : 0 < kappa)
    (hphase : 0 < contractedIdentityCoefficient c t + t)
    (heta : 0 < eta)
    (hroot : ouContractedInterpolation kappa c t x0 = z)
    (hx0 : radiusSquared x0 ≤
      nearBalancePreimageRadiusBudget kappa c t z)
    (hy : y ∈ localBox x0 (nearBalanceTargetSourceScale kappa c t eta z) 1) :
    radiusSquared (z - ouContractedInterpolation kappa c t y) ≤
      2 * eta ^ 2 := by
  have hnorm := nearBalanceLocalBox_maps_to_likelihood_ball
    hkappa hphase heta hroot hx0 hy
  have henergy := radiusSquared_le_two_productNormSq
    (ouContractedInterpolation kappa c t y - z)
  have hsq : ‖ouContractedInterpolation kappa c t y - z‖ ^ 2 ≤ eta ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) heta.le).2 hnorm
  have hrev : radiusSquared (z - ouContractedInterpolation kappa c t y) =
      radiusSquared (ouContractedInterpolation kappa c t y - z) := by
    unfold radiusSquared
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hrev]
  exact henergy.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))

/-- Actual-time fresh denominator under the target-independent relative-gap
condition. -/
theorem nearBalanceDenominatorLower_le
    {kappa c t eta theta : ℝ} (hkappa : 0 < kappa)
    (hc : c ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hphase : 0 < contractedIdentityCoefficient c t + t)
    (htheta0 : 0 ≤ theta)
    (htheta : theta ^ 2 *
      (1 + (4 + 3 * Real.pi / kappa) / 4) ≤ 1)
    (hrelative : |contractedIdentityCoefficient c t - t| ≤
      theta * (contractedIdentityCoefficient c t + t))
    (heta : 0 < eta) (z : ℝ × ℝ) :
    nearBalanceDenominatorLower kappa c t eta z ≤
      posteriorDenominator kappa c t z := by
  obtain ⟨x0, hroot, hx0lt⟩ :=
    exists_relativeGap_nearBalance_vector_preimage_with_quadratic_budget
      hkappa hc.2 ht.1 ht.2.le hphase htheta0 htheta hrelative z
  have hx0 : radiusSquared x0 ≤
      nearBalancePreimageRadiusBudget kappa c t z := hx0lt.le
  let d := nearBalanceTargetSourceScale kappa c t eta z
  let s := localBox x0 d 1
  have hd : 0 < d := by
    simpa [d] using nearBalanceTargetSourceScale_pos hkappa hphase heta z
  have hmass := (standardGaussianMeasure_localBox_bounds
    (x0 := x0) (ε := d) (R := 1)
    (B0 := nearBalancePreimageRadiusBudget kappa c t z)
    hd (by norm_num) hx0).1
  have hkernel : nearbyKernelLowerBound c t (2 * eta ^ 2) *
      standardGaussianMeasure s ≤ posteriorDenominator kappa c t z := by
    apply local_mass_mul_kernelLower_le_posteriorDenominator z
      (measurableSet_localBox x0 d 1)
    intro y hy
    apply nearbyKernelLowerBound_le_posteriorAdditiveKernel hc.1 ht.2
    apply nearBalance_radiusSquared_target_sub_center_le
      hkappa hphase heta hroot hx0
    simpa [s, d] using hy
  unfold nearBalanceDenominatorLower
  change nearbyKernelLowerBound c t (2 * eta ^ 2) *
      (localGaussianDensityLower
        (nearBalancePreimageRadiusBudget kappa c t z) d 1 *
        ENNReal.ofReal (4 * d ^ 2)) ≤ _
  have hmass' : localGaussianDensityLower
      (nearBalancePreimageRadiusBudget kappa c t z) d 1 *
        ENNReal.ofReal (4 * d ^ 2) ≤ standardGaussianMeasure s := by
    simpa [s] using hmass
  exact (mul_le_mul_right hmass' _).trans hkernel

theorem nearBalanceDenominatorLower_pos
    {kappa c t eta : ℝ} (hkappa : 0 < kappa) (hc : 0 < c)
    (ht : t < 1) (hphase : 0 < contractedIdentityCoefficient c t + t)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < nearBalanceDenominatorLower kappa c t eta z := by
  have hd := nearBalanceTargetSourceScale_pos hkappa hphase heta z
  unfold nearBalanceDenominatorLower nearbyKernelLowerBound
    localGaussianDensityLower
  rw [ENNReal.mul_pos_iff, ENNReal.mul_pos_iff]
  constructor
  · rw [ENNReal.ofReal_pos]
    exact posteriorKernelReal_pos hc ht
  constructor
  · rw [ENNReal.ofReal_pos]
    exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
      (Real.exp_pos _)
  · rw [ENNReal.ofReal_pos]
    nlinarith

theorem nearBalanceDenominatorLower_ne_top
    (kappa c t eta : ℝ) (z : ℝ × ℝ) :
    nearBalanceDenominatorLower kappa c t eta z ≠ ∞ := by
  unfold nearBalanceDenominatorLower nearbyKernelLowerBound
    localGaussianDensityLower
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem nearBalanceDenominatorLower_toReal_le
    {kappa c t eta theta : ℝ} (hkappa : 0 < kappa)
    (hc : c ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hphase : 0 < contractedIdentityCoefficient c t + t)
    (htheta0 : 0 ≤ theta)
    (htheta : theta ^ 2 *
      (1 + (4 + 3 * Real.pi / kappa) / 4) ≤ 1)
    (hrelative : |contractedIdentityCoefficient c t - t| ≤
      theta * (contractedIdentityCoefficient c t + t))
    (heta : 0 < eta) (z : ℝ × ℝ) :
    (nearBalanceDenominatorLower kappa c t eta z).toReal ≤
      posteriorDenominatorReal kappa c t z := by
  unfold posteriorDenominatorReal
  exact ENNReal.toReal_mono
    (ne_of_lt (posteriorDenominator_lt_top hc.1 ht.2 z))
    (nearBalanceDenominatorLower_le hkappa hc ht hphase htheta0 htheta
      hrelative heta z)

end

end VPSP.RadialTwistNearBalanceDenominator

#print axioms VPSP.RadialTwistNearBalanceDenominator.nearBalanceDenominatorLower_le
#print axioms VPSP.RadialTwistNearBalanceDenominator.nearBalanceDenominatorLower_toReal_le

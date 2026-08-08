import Research.NoiseSelectedRectification.RadialTwistBalancedLocalDenominator

/-!
# One source neighbourhood valid across the balance strip

The exact-balance preimage is retained while the interpolation time moves in
a quantitative strip.  A time-Lipschitz estimate for the actual contracted
centre and a time-uniform spatial Lipschitz scale show that one fixed Gaussian
source box remains inside the likelihood ball throughout the strip.  Thus the
denominator does not revert to the singular off-balance inverse bound.
-/

namespace VPSP.RadialTwistBalancedStripDenominator

open Set MeasureTheory
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistOUContractedLocalDenominator
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistBalancedRadialPreimage
open VPSP.RadialTwistBalancedLocalDenominator
open VPSP.PosteriorSeparationGate
open VPSP.TranslatedDilatedGaussianMass
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

/-- Exact affine dependence of the contracted centre on interpolation time. -/
theorem ouContractedInterpolation_sub_time
    (kappa c t s : ℝ) (x : ℝ × ℝ) :
    ouContractedInterpolation kappa c t x -
        ouContractedInterpolation kappa c s x =
      (t - s) • (affineRadialTwist kappa x - ouRetainedScale c • x) := by
  ext <;>
    simp [ouContractedInterpolation, smul_eq_mul] <;>
    ring

/-- Physical-time Lipschitz estimate. -/
theorem norm_ouContractedInterpolation_sub_time_le
    {c : ℝ} (hc0 : 0 ≤ c) (kappa t s : ℝ) (x : ℝ × ℝ) :
    ‖ouContractedInterpolation kappa c t x -
        ouContractedInterpolation kappa c s x‖ ≤
      3 * |t - s| * ‖x‖ := by
  rw [ouContractedInterpolation_sub_time, norm_smul, Real.norm_eq_abs]
  have hs := abs_ouRetainedScale_le_one hc0
  have hret : ‖ouRetainedScale c • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hs (norm_nonneg x)
  have hdiff : ‖affineRadialTwist kappa x - ouRetainedScale c • x‖ ≤
      3 * ‖x‖ := by
    calc
      ‖affineRadialTwist kappa x - ouRetainedScale c • x‖ ≤
          ‖affineRadialTwist kappa x‖ + ‖ouRetainedScale c • x‖ :=
        norm_sub_le _ _
      _ ≤ 2 * ‖x‖ + ‖x‖ :=
        add_le_add (norm_affineRadialTwist_le_two kappa x) hret
      _ = 3 * ‖x‖ := by ring
  calc
    |t - s| * ‖affineRadialTwist kappa x - ouRetainedScale c • x‖ ≤
        |t - s| * (3 * ‖x‖) :=
      mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = 3 * |t - s| * ‖x‖ := by ring

/-- Uniform spatial scale for every physical time in the strip. -/
def balancedStripLocalScale (kappa c : ℝ) (z : ℝ × ℝ) : ℝ :=
  4 + 12 * |kappa| * (1 + balancedPreimageRadiusBudget kappa c z)

def balancedStripSourceScale (kappa c eta : ℝ) (z : ℝ × ℝ) : ℝ :=
  min 1 (eta / (2 * balancedStripLocalScale kappa c z))

/-- The first term keeps the strip preterminal; the second spends half the
likelihood radius on movement of the exact-balance preimage centre. -/
def balancedStripTimeRadius (kappa c eta : ℝ) (z : ℝ × ℝ) : ℝ :=
  min (min (contractedBalanceTime c / 2)
      ((1 - contractedBalanceTime c) / 2))
    (eta / (6 * (1 + Real.sqrt (balancedPreimageRadiusBudget kappa c z))))

theorem balancedStripLocalScale_pos
    {kappa c : ℝ} (hkappa : 0 < kappa) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (z : ℝ × ℝ) :
    0 < balancedStripLocalScale kappa c z := by
  have hB := balancedPreimageRadiusBudget_pos hkappa hc0 hc1 z
  unfold balancedStripLocalScale
  positivity

theorem balancedStripSourceScale_pos
    {kappa c eta : ℝ} (hkappa : 0 < kappa) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < balancedStripSourceScale kappa c eta z := by
  unfold balancedStripSourceScale
  exact lt_min (by norm_num)
    (div_pos heta (mul_pos (by norm_num)
      (balancedStripLocalScale_pos hkappa hc0 hc1 z)))

theorem balancedStripTimeRadius_pos
    {kappa c eta : ℝ} (hkappa : 0 < kappa) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < balancedStripTimeRadius kappa c eta z := by
  unfold balancedStripTimeRadius
  apply lt_min
  · apply lt_min
    · positivity [contractedBalanceTime_pos hc0 hc1]
    · linarith [contractedBalanceTime_lt_one hc0 hc1]
  · have hB := balancedPreimageRadiusBudget_pos hkappa hc0 hc1 z
    positivity

theorem contractedLocalScale_le_balancedStripLocalScale
    {kappa c t : ℝ} {x0 z : ℝ × ℝ}
    (hc0 : 0 ≤ c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx0 : radiusSquared x0 ≤ balancedPreimageRadiusBudget kappa c z) :
    contractedLocalScale kappa c t x0 ≤ balancedStripLocalScale kappa c z := by
  have hs := abs_ouRetainedScale_le_one hc0
  have h1t : |1 - t| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have ht : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  unfold contractedLocalScale balancedStripLocalScale localTwistScale
  rw [abs_mul]
  have hsource : |1 - t| * |ouRetainedScale c| ≤ 1 := by
    nlinarith [abs_nonneg (1 - t), abs_nonneg (ouRetainedScale c)]
  have htwist :
      |t| * (2 + 12 * |kappa| * (1 + radiusSquared x0)) ≤
        2 + 12 * |kappa| * (1 + balancedPreimageRadiusBudget kappa c z) := by
    have hbase : 0 ≤ 2 + 12 * |kappa| * (1 + radiusSquared x0) := by
      unfold radiusSquared
      positivity
    have hx :
        2 + 12 * |kappa| * (1 + radiusSquared x0) ≤
          2 + 12 * |kappa| * (1 + balancedPreimageRadiusBudget kappa c z) := by
      gcongr
    exact (mul_le_of_le_one_left hbase ht).trans hx
  linarith

/-- One exact-balance preimage box remains in the likelihood ball for every
time in the quantitative strip. -/
theorem balancedStripLocalBox_maps_to_likelihood_ball
    {kappa c eta t : ℝ} {x0 z y : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (heta : 0 < eta) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hroot : ouContractedInterpolation kappa c (contractedBalanceTime c) x0 = z)
    (hx0 : radiusSquared x0 ≤ balancedPreimageRadiusBudget kappa c z)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z)
    (hy : y ∈ localBox x0 (balancedStripSourceScale kappa c eta z) 1) :
    ‖ouContractedInterpolation kappa c t y - z‖ ≤ eta := by
  let d := balancedStripSourceScale kappa c eta z
  let L := balancedStripLocalScale kappa c z
  have hd0 : 0 ≤ d :=
    (balancedStripSourceScale_pos hkappa hc0 hc1 heta z).le
  have hd1 : d ≤ 1 := min_le_left _ _
  have hL : 0 < L := balancedStripLocalScale_pos hkappa hc0 hc1 z
  have hdL : L * d ≤ eta / 2 := by
    have hd : d ≤ eta / (2 * L) := min_le_right _ _
    calc
      L * d ≤ L * (eta / (2 * L)) := mul_le_mul_of_nonneg_left hd hL.le
      _ = eta / 2 := by field_simp [ne_of_gt hL]
  have hyd : ‖y - x0‖ ≤ d := by
    rcases (mem_localBox_iff.mp hy) with ⟨h1l, h1u, h2l, h2u⟩
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    constructor <;> simp only [Prod.fst_sub, Prod.snd_sub] <;>
      rw [abs_le] <;> constructor <;> dsimp [d] at * <;> nlinarith
  have hspaceScale := contractedLocalScale_le_balancedStripLocalScale
    hc0 ht0 ht1 hx0
  have hspace : ‖ouContractedInterpolation kappa c t y -
      ouContractedInterpolation kappa c t x0‖ ≤ eta / 2 := by
    have hlip := ouContractedInterpolation_local_lipschitz
      (κ := kappa) (c := c) (t := t) (x0 := x0) (y := y) (hyd.trans hd1)
    calc
      _ ≤ contractedLocalScale kappa c t x0 * ‖y - x0‖ := hlip
      _ ≤ contractedLocalScale kappa c t x0 * d :=
        mul_le_mul_of_nonneg_left hyd (contractedLocalScale_pos _ _ _ _).le
      _ ≤ L * d := mul_le_mul_of_nonneg_right hspaceScale hd0
      _ ≤ eta / 2 := hdL
  have hxnorm : ‖x0‖ ≤ Real.sqrt (balancedPreimageRadiusBudget kappa c z) := by
    have hsq := productNormSq_le_radiusSquared x0
    have hB0 : 0 ≤ balancedPreimageRadiusBudget kappa c z :=
      (balancedPreimageRadiusBudget_pos hkappa hc0 hc1 z).le
    have hsqrt := Real.sq_sqrt hB0
    nlinarith [norm_nonneg x0, Real.sqrt_nonneg
      (balancedPreimageRadiusBudget kappa c z)]
  have htimeSmall : |t - contractedBalanceTime c| ≤
      eta / (6 * (1 + Real.sqrt (balancedPreimageRadiusBudget kappa c z))) :=
    htime.trans (min_le_right _ _)
  have hmove : ‖ouContractedInterpolation kappa c t x0 - z‖ ≤ eta / 2 := by
    rw [← hroot]
    have htimeBound := norm_ouContractedInterpolation_sub_time_le
      hc0 kappa t (contractedBalanceTime c) x0
    have hden : 0 < 1 + Real.sqrt (balancedPreimageRadiusBudget kappa c z) := by
      positivity
    have hprod : 3 * |t - contractedBalanceTime c| * ‖x0‖ ≤ eta / 2 := by
      calc
        3 * |t - contractedBalanceTime c| * ‖x0‖ ≤
            3 * |t - contractedBalanceTime c| *
              Real.sqrt (balancedPreimageRadiusBudget kappa c z) := by gcongr
        _ ≤ 3 * (eta / (6 * (1 + Real.sqrt
              (balancedPreimageRadiusBudget kappa c z)))) *
              Real.sqrt (balancedPreimageRadiusBudget kappa c z) := by gcongr
        _ ≤ eta / 2 := by
          have hsqrt0 := Real.sqrt_nonneg (balancedPreimageRadiusBudget kappa c z)
          field_simp [ne_of_gt hden]
          nlinarith
    exact htimeBound.trans hprod
  calc
    ‖ouContractedInterpolation kappa c t y - z‖ ≤
        ‖ouContractedInterpolation kappa c t y -
          ouContractedInterpolation kappa c t x0‖ +
        ‖ouContractedInterpolation kappa c t x0 - z‖ := by
      rw [show ouContractedInterpolation kappa c t y - z =
          (ouContractedInterpolation kappa c t y -
            ouContractedInterpolation kappa c t x0) +
          (ouContractedInterpolation kappa c t x0 - z) by abel]
      exact norm_add_le _ _
    _ ≤ eta / 2 + eta / 2 := add_le_add hspace hmove
    _ = eta := by ring

def balancedStripDenominatorLower
    (kappa c eta t : ℝ) (z : ℝ × ℝ) : ENNReal :=
  nearbyKernelLowerBound c t (2 * eta ^ 2) *
    (localGaussianDensityLower
      (balancedPreimageRadiusBudget kappa c z)
      (balancedStripSourceScale kappa c eta z) 1 *
      ENNReal.ofReal (4 * balancedStripSourceScale kappa c eta z ^ 2))

/-- A time-independent likelihood floor on the strip. -/
def balancedStripKernelLower (c eta : ℝ) : ENNReal :=
  ENNReal.ofReal ((2 * Real.pi * c)⁻¹ *
    Real.exp (-(2 * eta ^ 2) /
      (2 * (((1 - contractedBalanceTime c) / 2) ^ 2 * c))))

theorem balancedStripKernelLower_le_nearbyKernel
    {kappa c eta t : ℝ} (_hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (z : ℝ × ℝ)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z) :
    balancedStripKernelLower c eta ≤
      nearbyKernelLowerBound c t (2 * eta ^ 2) := by
  let tstar := contractedBalanceTime c
  let v0 := ((1 - tstar) / 2) ^ 2 * c
  let v := ouPosteriorVariance c t
  have htstar : tstar < 1 := contractedBalanceTime_lt_one hc0.le hc1
  have htime' : |t - tstar| ≤ (1 - tstar) / 2 := by
    exact htime.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htupper : t ≤ (1 + tstar) / 2 := by
    have hraw : t - tstar ≤ (1 - tstar) / 2 :=
      (le_abs_self (t - tstar)).trans htime'
    linarith
  have hgap0 : 0 < (1 - tstar) / 2 := by linarith
  have hgap : (1 - tstar) / 2 ≤ 1 - t := by linarith
  have hgapUpper : 1 - t ≤ 1 := by linarith [ht.1]
  have hv0 : 0 < v0 := by dsimp [v0]; positivity
  have hv : 0 < v := by
    dsimp [v]
    exact ouPosteriorVariance_pos hc0 ht.2
  have hv0v : v0 ≤ v := by
    dsimp [v0, v, ouPosteriorVariance]
    have hsquare := (sq_le_sq₀ hgap0.le (by linarith [ht.2])).2 hgap
    exact mul_le_mul_of_nonneg_right hsquare hc0.le
  have hvc : v ≤ c := by
    dsimp [v, ouPosteriorVariance]
    have hsquare : (1 - t) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (1 - t), hgapUpper]
    nlinarith
  have hpref : (2 * Real.pi * c)⁻¹ ≤ (2 * Real.pi * v)⁻¹ := by
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact mul_le_mul_of_nonneg_left hvc (by positivity)
  have hinv : (2 * v)⁻¹ ≤ (2 * v0)⁻¹ := by
    exact (inv_le_inv₀ (by positivity) (by positivity)).2
      (mul_le_mul_of_nonneg_left hv0v (by norm_num))
  have hexponent : -(2 * eta ^ 2) / (2 * v0) ≤
      -(2 * eta ^ 2) / (2 * v) := by
    simp only [div_eq_mul_inv]
    have hq : 0 ≤ 2 * eta ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hinv hq]
  have hexp : Real.exp (-(2 * eta ^ 2) / (2 * v0)) ≤
      Real.exp (-(2 * eta ^ 2) / (2 * v)) :=
    Real.exp_le_exp.mpr hexponent
  unfold balancedStripKernelLower nearbyKernelLowerBound posteriorKernelReal
  apply ENNReal.ofReal_le_ofReal
  dsimp [v0, v, tstar] at hpref hexp ⊢
  exact mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)

/-- A genuinely time-uniform denominator floor on the quantitative strip. -/
def balancedStripUniformDenominatorLower
    (kappa c eta : ℝ) (z : ℝ × ℝ) : ENNReal :=
  balancedStripKernelLower c eta *
    (localGaussianDensityLower
      (balancedPreimageRadiusBudget kappa c z)
      (balancedStripSourceScale kappa c eta z) 1 *
      ENNReal.ofReal (4 * balancedStripSourceScale kappa c eta z ^ 2))

/-- Actual denominator lower bound throughout the declared balance strip,
built from one exact-balance preimage and one fixed source box. -/
theorem balancedStripDenominatorLower_le
    {kappa c eta t : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta)
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (z : ℝ × ℝ)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z)
    :
    balancedStripDenominatorLower kappa c eta t z ≤
      posteriorDenominator kappa c t z := by
  obtain ⟨x0, hroot, hx0lt⟩ :=
    exists_balanced_vector_preimage_with_quadratic_budget
      hkappa hc0.le hc1 z
  have hx0 : radiusSquared x0 ≤ balancedPreimageRadiusBudget kappa c z :=
    hx0lt.le
  let d := balancedStripSourceScale kappa c eta z
  let s := localBox x0 d 1
  have hd : 0 < d := by
    simpa [d] using balancedStripSourceScale_pos hkappa hc0.le hc1 heta z
  have hmass := (standardGaussianMeasure_localBox_bounds
    (x0 := x0) (ε := d) (R := 1)
    (B0 := balancedPreimageRadiusBudget kappa c z) hd (by norm_num) hx0).1
  have hkernel : nearbyKernelLowerBound c t (2 * eta ^ 2) *
      standardGaussianMeasure s ≤ posteriorDenominator kappa c t z := by
    apply local_mass_mul_kernelLower_le_posteriorDenominator z
      (measurableSet_localBox x0 d 1)
    intro y hy
    apply nearbyKernelLowerBound_le_posteriorAdditiveKernel hc0 ht.2
    have hnorm := balancedStripLocalBox_maps_to_likelihood_ball
      hkappa hc0.le hc1 heta ht.1 ht.2.le hroot hx0 htime (by simpa [s, d] using hy)
    have henergy := radiusSquared_le_two_productNormSq
      (z - ouContractedInterpolation kappa c t y)
    have hsq : ‖z - ouContractedInterpolation kappa c t y‖ ^ 2 ≤ eta ^ 2 := by
      rw [norm_sub_rev]
      exact (sq_le_sq₀ (norm_nonneg _) heta.le).2 hnorm
    exact henergy.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
  unfold balancedStripDenominatorLower
  change nearbyKernelLowerBound c t (2 * eta ^ 2) *
      (localGaussianDensityLower (balancedPreimageRadiusBudget kappa c z) d 1 *
        ENNReal.ofReal (4 * d ^ 2)) ≤ _
  have hmass' : localGaussianDensityLower
      (balancedPreimageRadiusBudget kappa c z) d 1 *
        ENNReal.ofReal (4 * d ^ 2) ≤ standardGaussianMeasure s := by
    simpa [s] using hmass
  exact (mul_le_mul_right hmass' _).trans hkernel

theorem balancedStripUniformDenominatorLower_le
    {kappa c eta t : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (z : ℝ × ℝ)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z) :
    balancedStripUniformDenominatorLower kappa c eta z ≤
      posteriorDenominator kappa c t z := by
  have hk := balancedStripKernelLower_le_nearbyKernel
    hkappa hc0 hc1 heta ht z htime
  have hstrip := balancedStripDenominatorLower_le
    hkappa hc0 hc1 heta ht z htime
  unfold balancedStripUniformDenominatorLower
  calc
    balancedStripKernelLower c eta *
        (localGaussianDensityLower (balancedPreimageRadiusBudget kappa c z)
          (balancedStripSourceScale kappa c eta z) 1 *
          ENNReal.ofReal (4 * balancedStripSourceScale kappa c eta z ^ 2)) ≤
      nearbyKernelLowerBound c t (2 * eta ^ 2) *
        (localGaussianDensityLower (balancedPreimageRadiusBudget kappa c z)
          (balancedStripSourceScale kappa c eta z) 1 *
          ENNReal.ofReal (4 * balancedStripSourceScale kappa c eta z ^ 2)) := by
      gcongr
    _ ≤ posteriorDenominator kappa c t z := by
      exact hstrip

theorem balancedStripUniformDenominatorLower_pos
    {kappa c eta : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < balancedStripUniformDenominatorLower kappa c eta z := by
  have hd := balancedStripSourceScale_pos hkappa hc0.le hc1 heta z
  have htstar := contractedBalanceTime_lt_one hc0.le hc1
  unfold balancedStripUniformDenominatorLower balancedStripKernelLower
    localGaussianDensityLower
  rw [ENNReal.mul_pos_iff, ENNReal.mul_pos_iff]
  constructor
  · rw [ENNReal.ofReal_pos]
    have hgap : 0 < (1 - contractedBalanceTime c) / 2 := by linarith
    exact mul_pos (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hc0))
      (Real.exp_pos _)
  constructor
  · rw [ENNReal.ofReal_pos]
    exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
      (Real.exp_pos _)
  · rw [ENNReal.ofReal_pos]
    nlinarith

theorem balancedStripUniformDenominatorLower_ne_top
    (kappa c eta : ℝ) (z : ℝ × ℝ) :
    balancedStripUniformDenominatorLower kappa c eta z ≠ ∞ := by
  unfold balancedStripUniformDenominatorLower balancedStripKernelLower
    localGaussianDensityLower
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem balancedStripUniformDenominatorLower_toReal_pos
    {kappa c eta : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < (balancedStripUniformDenominatorLower kappa c eta z).toReal :=
  ENNReal.toReal_pos
    (ne_of_gt (balancedStripUniformDenominatorLower_pos
      hkappa hc0 hc1 heta z))
    (balancedStripUniformDenominatorLower_ne_top kappa c eta z)

theorem balancedStripUniformDenominatorLower_toReal_le
    {kappa c eta t : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (z : ℝ × ℝ)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z) :
    (balancedStripUniformDenominatorLower kappa c eta z).toReal ≤
      posteriorDenominatorReal kappa c t z := by
  unfold posteriorDenominatorReal
  exact ENNReal.toReal_mono
    (ne_of_lt (posteriorDenominator_lt_top hc0 ht.2 z))
    (balancedStripUniformDenominatorLower_le
      hkappa hc0 hc1 heta ht z htime)

end

end VPSP.RadialTwistBalancedStripDenominator

#print axioms VPSP.RadialTwistBalancedStripDenominator.norm_ouContractedInterpolation_sub_time_le
#print axioms VPSP.RadialTwistBalancedStripDenominator.balancedStripDenominatorLower_le

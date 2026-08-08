import Research.NoiseSelectedRectification.RadialTwistNearBalanceDenominator
import Research.NoiseSelectedRectification.RadialTwistOUOffBalanceConditionalMoment

/-!
# Radial factorization of the actual-time transition denominator

The near-balance preimage is selected at the time being conditioned on.  On a
compact physical parameter box and under a fixed positive lower bound for the
sum phase coefficient, its fresh-box denominator admits a radial Gaussian
lower bound.  No exact-balance root is transported across time.
-/

namespace VPSP.RadialTwistNearBalanceRadialDenominator

open Set
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUOffBalanceConditionalMoment
open VPSP.RadialTwistNearBalanceDenominator
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.PosteriorSeparationGate
open VPSP.TranslatedDilatedGaussianMass
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

def nearBalanceRadialPreimageBase (kappa : ℝ) : ℝ :=
  4 + 3 * Real.pi / kappa

def nearBalanceRadialDenominatorExponent (phaseLower : ℝ) : ℝ :=
  2 / phaseLower ^ 2

def nearBalanceRadialLocalScaleCoefficient
    (kappa phaseLower : ℝ) : ℝ :=
  4 + 12 * kappa *
    (1 + nearBalanceRadialPreimageBase kappa +
      nearBalanceRadialDenominatorExponent phaseLower)

def nearBalanceRadialSourceBase (kappa phaseLower : ℝ) : ℝ :=
  min 1 (nearBalanceRadialLocalScaleCoefficient kappa phaseLower)⁻¹

def nearBalanceRadialDenominatorBase
    (kappa phaseLower cMin cMax T : ℝ) : ℝ :=
  compactLikelihoodLower cMin cMax T *
    ((2 * Real.pi)⁻¹ *
      Real.exp (-(nearBalanceRadialPreimageBase kappa + 2))) *
    (4 * nearBalanceRadialSourceBase kappa phaseLower ^ 2)

theorem nearBalanceRadialPreimageBase_pos
    {kappa : ℝ} (hkappa : 0 < kappa) :
    0 < nearBalanceRadialPreimageBase kappa := by
  unfold nearBalanceRadialPreimageBase
  positivity

theorem nearBalanceRadialDenominatorExponent_pos
    {phaseLower : ℝ} (hphaseLower : 0 < phaseLower) :
    0 < nearBalanceRadialDenominatorExponent phaseLower := by
  unfold nearBalanceRadialDenominatorExponent
  positivity

theorem nearBalanceRadialLocalScaleCoefficient_pos
    {kappa phaseLower : ℝ} (hkappa : 0 < kappa)
    (hphaseLower : 0 < phaseLower) :
    0 < nearBalanceRadialLocalScaleCoefficient kappa phaseLower := by
  unfold nearBalanceRadialLocalScaleCoefficient
  positivity [nearBalanceRadialPreimageBase_pos hkappa,
    nearBalanceRadialDenominatorExponent_pos hphaseLower]

theorem nearBalanceRadialSourceBase_pos
    {kappa phaseLower : ℝ} (hkappa : 0 < kappa)
    (hphaseLower : 0 < phaseLower) :
    0 < nearBalanceRadialSourceBase kappa phaseLower := by
  unfold nearBalanceRadialSourceBase
  exact lt_min (by norm_num) (inv_pos.mpr
    (nearBalanceRadialLocalScaleCoefficient_pos hkappa hphaseLower))

theorem nearBalanceRadialDenominatorBase_pos
    {kappa phaseLower cMin cMax T : ℝ}
    (hkappa : 0 < kappa) (hphaseLower : 0 < phaseLower)
    (hcMin : 0 < cMin) (hcMax : 0 < cMax) (hT : T < 1) :
    0 < nearBalanceRadialDenominatorBase
      kappa phaseLower cMin cMax T := by
  unfold nearBalanceRadialDenominatorBase
  positivity [compactLikelihoodLower_pos hcMin hcMax hT,
    nearBalanceRadialSourceBase_pos hkappa hphaseLower]

theorem nearBalancePreimageRadiusBudget_le_radial
    {kappa c t phaseLower : ℝ} (hkappa : 0 < kappa)
    (hphaseLower : 0 < phaseLower)
    (hphase : phaseLower ≤ contractedIdentityCoefficient c t + t)
    (z : ℝ × ℝ) :
    nearBalancePreimageRadiusBudget kappa c t z ≤
      nearBalanceRadialPreimageBase kappa +
        nearBalanceRadialDenominatorExponent phaseLower * ‖z‖ ^ 2 := by
  let p := contractedIdentityCoefficient c t + t
  have hp : 0 < p := hphaseLower.trans_le hphase
  have hpSq : phaseLower ^ 2 ≤ p ^ 2 :=
    (sq_le_sq₀ hphaseLower.le hp.le).2 hphase
  have hdiv : radiusSquared z / p ^ 2 ≤
      radiusSquared z / phaseLower ^ 2 :=
    div_le_div_of_nonneg_left (by unfold radiusSquared; positivity)
      (sq_pos_of_pos hphaseLower) hpSq
  have hz := radiusSquared_le_two_productNormSq z
  unfold nearBalancePreimageRadiusBudget nearBalanceRadialPreimageBase
    nearBalanceRadialDenominatorExponent
  dsimp [p] at hdiv
  calc
    4 + radiusSquared z / (contractedIdentityCoefficient c t + t) ^ 2 +
          3 * Real.pi / kappa ≤
        4 + radiusSquared z / phaseLower ^ 2 +
          3 * Real.pi / kappa := by gcongr
    _ ≤ 4 + (2 * ‖z‖ ^ 2) / phaseLower ^ 2 +
          3 * Real.pi / kappa := by gcongr
    _ = 4 + 3 * Real.pi / kappa +
        2 / phaseLower ^ 2 * ‖z‖ ^ 2 := by
      field_simp [ne_of_gt hphaseLower]
      ring

theorem nearBalanceTargetLocalScale_le_radial
    {kappa c t phaseLower : ℝ} (hkappa : 0 < kappa)
    (hc0 : 0 ≤ c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hphaseLower : 0 < phaseLower)
    (hphase : phaseLower ≤ contractedIdentityCoefficient c t + t)
    (z : ℝ × ℝ) :
    nearBalanceTargetLocalScale kappa c t z ≤
      nearBalanceRadialLocalScaleCoefficient kappa phaseLower *
        (1 + ‖z‖ ^ 2) := by
  let B := nearBalancePreimageRadiusBudget kappa c t z
  let B0 := nearBalanceRadialPreimageBase kappa
  let b := nearBalanceRadialDenominatorExponent phaseLower
  let r2 := ‖z‖ ^ 2
  have hB : B ≤ B0 + b * r2 := by
    simpa [B, B0, b, r2] using nearBalancePreimageRadiusBudget_le_radial
      hkappa hphaseLower hphase z
  have hs := abs_ouRetainedScale_le_one hc0
  have h1t : |1 - t| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have htAbs : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  have hsource : |(1 - t) * ouRetainedScale c| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (1 - t), abs_nonneg (ouRetainedScale c)]
  have hBpos : 0 < B := by
    simpa [B] using nearBalancePreimageRadiusBudget_pos hkappa
      (hphaseLower.trans_le hphase) z
  have hinner :
      2 + 12 * |kappa| * (1 + B) ≤
        2 + 12 * kappa * (1 + B0 + b * r2) := by
    rw [abs_of_pos hkappa]
    have hi : 1 + B ≤ 1 + B0 + b * r2 := by linarith
    simpa [add_comm] using add_le_add_left
      (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 12 * kappa)) 2
  have hbase : nearBalanceTargetLocalScale kappa c t z ≤
      4 + 12 * kappa * (1 + B0 + b * r2) := by
    unfold nearBalanceTargetLocalScale
    calc
      1 + |(1 - t) * ouRetainedScale c| +
          |t| * (2 + 12 * |kappa| * (1 + B)) ≤
        1 + 1 + 1 * (2 + 12 * kappa * (1 + B0 + b * r2)) := by
          gcongr
      _ = 4 + 12 * kappa * (1 + B0 + b * r2) := by ring
  have hB0 := nearBalanceRadialPreimageBase_pos hkappa
  have hb := nearBalanceRadialDenominatorExponent_pos hphaseLower
  have hr2 : 0 ≤ r2 := by dsimp [r2]; positivity
  unfold nearBalanceRadialLocalScaleCoefficient
  dsimp [B0, b, r2] at hbase ⊢
  calc
    nearBalanceTargetLocalScale kappa c t z ≤
        4 + 12 * kappa * (1 + nearBalanceRadialPreimageBase kappa +
          nearBalanceRadialDenominatorExponent phaseLower * ‖z‖ ^ 2) := hbase
    _ ≤ (4 + 12 * kappa *
          (1 + nearBalanceRadialPreimageBase kappa +
            nearBalanceRadialDenominatorExponent phaseLower)) *
        (1 + ‖z‖ ^ 2) := by
      have hkb : 0 ≤ 12 * kappa *
          nearBalanceRadialDenominatorExponent phaseLower := by positivity
      have hbaseCoef : 0 ≤ 4 + 12 * kappa *
          (1 + nearBalanceRadialPreimageBase kappa) := by positivity
      rw [show
        (4 + 12 * kappa *
            (1 + nearBalanceRadialPreimageBase kappa +
              nearBalanceRadialDenominatorExponent phaseLower)) *
            (1 + ‖z‖ ^ 2) =
          (4 + 12 * kappa *
            (1 + nearBalanceRadialPreimageBase kappa +
              nearBalanceRadialDenominatorExponent phaseLower * ‖z‖ ^ 2)) +
          12 * kappa * nearBalanceRadialDenominatorExponent phaseLower +
          (4 + 12 * kappa *
            (1 + nearBalanceRadialPreimageBase kappa)) * ‖z‖ ^ 2 by ring]
      nlinarith [hkb, mul_nonneg hbaseCoef (sq_nonneg ‖z‖)]

theorem nearBalanceRadialSourceScale_lower
    {kappa c t phaseLower : ℝ} (hkappa : 0 < kappa)
    (hc0 : 0 ≤ c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hphaseLower : 0 < phaseLower)
    (hphase : phaseLower ≤ contractedIdentityCoefficient c t + t)
    (z : ℝ × ℝ) :
    nearBalanceRadialSourceBase kappa phaseLower * (1 + ‖z‖ ^ 2)⁻¹ ≤
      nearBalanceTargetSourceScale kappa c t 1 z := by
  let A := nearBalanceRadialLocalScaleCoefficient kappa phaseLower
  let L := nearBalanceTargetLocalScale kappa c t z
  let d0 := nearBalanceRadialSourceBase kappa phaseLower
  have hA : 0 < A := by
    simpa [A] using nearBalanceRadialLocalScaleCoefficient_pos
      hkappa hphaseLower
  have hL : 0 < L := by
    simpa [L] using nearBalanceTargetLocalScale_pos hkappa
      (hphaseLower.trans_le hphase) z
  have hLA : L ≤ A * (1 + ‖z‖ ^ 2) := by
    simpa [L, A] using nearBalanceTargetLocalScale_le_radial
      hkappa hc0 ht0 ht1 hphaseLower hphase z
  have hinv0 : 0 ≤ (1 + ‖z‖ ^ 2)⁻¹ := by positivity
  have hd01 : d0 ≤ 1 := by
    dsimp [d0, nearBalanceRadialSourceBase]
    exact min_le_left _ _
  have hleftOne : d0 * (1 + ‖z‖ ^ 2)⁻¹ ≤ 1 := by
    calc
      d0 * (1 + ‖z‖ ^ 2)⁻¹ ≤ 1 * (1 + ‖z‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hd01 hinv0
      _ ≤ 1 := by
        simpa using (inv_le_one₀ (by positivity : 0 < 1 + ‖z‖ ^ 2)).2
          (le_add_of_nonneg_right (sq_nonneg _))
  have hd0A : d0 ≤ A⁻¹ := by
    dsimp [d0, nearBalanceRadialSourceBase]
    exact min_le_right _ _
  have hinv : (A * (1 + ‖z‖ ^ 2))⁻¹ ≤ L⁻¹ :=
    (inv_le_inv₀ (by positivity) hL).2 hLA
  have hleftInv : d0 * (1 + ‖z‖ ^ 2)⁻¹ ≤ L⁻¹ := by
    calc
      d0 * (1 + ‖z‖ ^ 2)⁻¹ ≤ A⁻¹ * (1 + ‖z‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hd0A hinv0
      _ = (A * (1 + ‖z‖ ^ 2))⁻¹ := by rw [mul_inv]
      _ ≤ L⁻¹ := hinv
  unfold nearBalanceTargetSourceScale
  simpa [L, one_div] using le_min hleftOne hleftInv

theorem nearBalanceDenominatorLower_one_toReal_formula
    {kappa c t : ℝ} (hc : 0 < c) (ht : t < 1)
    (z : ℝ × ℝ) :
    (nearBalanceDenominatorLower kappa c t 1 z).toReal =
      posteriorKernelReal c t 2 *
        (((2 * Real.pi)⁻¹) *
          Real.exp (-(nearBalancePreimageRadiusBudget kappa c t z +
            2 * nearBalanceTargetSourceScale kappa c t 1 z ^ 2))) *
        (4 * nearBalanceTargetSourceScale kappa c t 1 z ^ 2) := by
  have hk : 0 ≤ posteriorKernelReal c t 2 :=
    (posteriorKernelReal_pos hc ht).le
  have hdensity : 0 ≤ ((2 * Real.pi)⁻¹) *
      Real.exp (-(2 * (nearBalancePreimageRadiusBudget kappa c t z +
        2 * nearBalanceTargetSourceScale kappa c t 1 z ^ 2)) / 2) := by
    positivity
  have hvolume : 0 ≤
      4 * nearBalanceTargetSourceScale kappa c t 1 z ^ 2 := by positivity
  unfold nearBalanceDenominatorLower nearbyKernelLowerBound
    localGaussianDensityLower localRadiusUpper
  simp only [one_pow, mul_one]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hk, ENNReal.toReal_ofReal hdensity,
    ENNReal.toReal_ofReal hvolume]
  ring_nf

/-- Explicit radial lower bound for the genuine actual-time transition
denominator. -/
theorem nearBalanceRadialDenominatorLower_le
    {kappa c t phaseLower cMin cMax T : ℝ}
    (hkappa : 0 < kappa) (hphaseLower : 0 < phaseLower)
    (hcMin : 0 < cMin) (hcMinC : cMin ≤ c) (hcCMax : c ≤ cMax)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1)
    (hphase : phaseLower ≤ contractedIdentityCoefficient c t + t)
    (z : ℝ × ℝ) :
    nearBalanceRadialDenominatorBase kappa phaseLower cMin cMax T *
        Real.exp (-nearBalanceRadialDenominatorExponent phaseLower *
          ‖z‖ ^ 2) *
        (1 + ‖z‖ ^ 2)⁻¹ ^ 2 ≤
      (nearBalanceDenominatorLower kappa c t 1 z).toReal := by
  let r2 := ‖z‖ ^ 2
  let b := nearBalanceRadialDenominatorExponent phaseLower
  let B0 := nearBalanceRadialPreimageBase kappa
  let d0 := nearBalanceRadialSourceBase kappa phaseLower
  let d := nearBalanceTargetSourceScale kappa c t 1 z
  have hc : 0 < c := hcMin.trans_le hcMinC
  have ht1 : t < 1 := htT.trans_lt hT
  have hB := nearBalancePreimageRadiusBudget_le_radial
    hkappa hphaseLower hphase z
  have hdLower := nearBalanceRadialSourceScale_lower
    hkappa hc.le ht0 (htT.trans hT.le) hphaseLower hphase z
  have hd0 : 0 < d0 := by
    simpa [d0] using nearBalanceRadialSourceBase_pos hkappa hphaseLower
  have hd : 0 < d := by
    simpa [d] using nearBalanceTargetSourceScale_pos hkappa
      (hphaseLower.trans_le hphase) (by norm_num) z
  have hd1 : d ≤ 1 := by
    dsimp [d, nearBalanceTargetSourceScale]
    exact min_le_left _ _
  have hpriorExponent :
      nearBalancePreimageRadiusBudget kappa c t z + 2 * d ^ 2 ≤
        B0 + 2 + b * r2 := by
    dsimp [B0, b, r2] at hB ⊢
    nlinarith [sq_le_sq₀ hd.le (by norm_num : (0 : ℝ) ≤ 1) |>.2 hd1]
  have hexp : Real.exp (-(B0 + 2)) * Real.exp (-b * r2) ≤
      Real.exp (-(nearBalancePreimageRadiusBudget kappa c t z +
        2 * d ^ 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hscaleSq : d0 ^ 2 * (1 + r2)⁻¹ ^ 2 ≤ d ^ 2 := by
    have hnonneg : 0 ≤ d0 * (1 + r2)⁻¹ := by positivity
    have hsquare := (sq_le_sq₀ hnonneg hd.le).2
      (by simpa [d0, d, r2] using hdLower)
    simpa [mul_pow] using hsquare
  have hkernel := compactLikelihoodLower_le_kernel
    hcMin hcMinC hcCMax ht0 htT hT
  rw [nearBalanceDenominatorLower_one_toReal_formula hc ht1]
  unfold nearBalanceRadialDenominatorBase
  dsimp [B0, b, d0, d, r2] at hexp hscaleSq ⊢
  have hK0 : 0 ≤ compactLikelihoodLower cMin cMax T :=
    (compactLikelihoodLower_pos hcMin (hc.trans_le hcCMax) hT).le
  have hp0 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hKpost : 0 ≤ posteriorKernelReal c t 2 :=
    (posteriorKernelReal_pos (q := 2) hc ht1).le
  calc
    _ = compactLikelihoodLower cMin cMax T *
        ((2 * Real.pi)⁻¹ *
          (Real.exp (-(nearBalanceRadialPreimageBase kappa + 2)) *
            Real.exp (-nearBalanceRadialDenominatorExponent phaseLower *
              ‖z‖ ^ 2))) *
        (4 * (nearBalanceRadialSourceBase kappa phaseLower ^ 2 *
          (1 + ‖z‖ ^ 2)⁻¹ ^ 2)) := by ring
    _ ≤ posteriorKernelReal c t 2 *
        ((2 * Real.pi)⁻¹ *
          Real.exp (-(nearBalancePreimageRadiusBudget kappa c t z +
            2 * nearBalanceTargetSourceScale kappa c t 1 z ^ 2))) *
        (4 * nearBalanceTargetSourceScale kappa c t 1 z ^ 2) := by
      gcongr

end

end VPSP.RadialTwistNearBalanceRadialDenominator

#print axioms VPSP.RadialTwistNearBalanceRadialDenominator.nearBalanceRadialDenominatorLower_le

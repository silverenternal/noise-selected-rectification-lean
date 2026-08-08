import Research.NoiseSelectedRectification.RadialTwistBalancedStripParameterSelection
import Research.NoiseSelectedRectification.RadialTwistOUOffBalanceConditionalMoment

/-!
# Radial factorization of the balance-strip denominator

The fresh-preimage denominator is converted here into an explicit radial
Gaussian lower bound.  This is the denominator half of the final CM3 scalar
comparison: the shrinking source box costs exactly two inverse quadratic
factors, while the selected preimage contributes one Gaussian exponent.
-/

namespace VPSP.RadialTwistBalancedStripRadialDenominator

open Set
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistBalancedLocalDenominator
open VPSP.RadialTwistBalancedStripDenominator
open VPSP.TranslatedDilatedGaussianMass

noncomputable section

def balancedStripPreimageBase (kappa : ℝ) : ℝ :=
  4 + 3 * Real.pi / kappa

def balancedStripDenominatorExponent (c : ℝ) : ℝ :=
  1 / (2 * contractedBalanceTime c ^ 2)

/-- One coefficient dominates both the constant and quadratic parts of the
strip spatial Lipschitz scale. -/
def balancedStripLocalScaleCoefficient (kappa c : ℝ) : ℝ :=
  4 + 12 * kappa *
    (1 + balancedStripPreimageBase kappa + balancedStripDenominatorExponent c)

def balancedStripRadialSourceBase (kappa c eta : ℝ) : ℝ :=
  min 1 (eta / (2 * balancedStripLocalScaleCoefficient kappa c))

def balancedStripRadialDenominatorBase (kappa c eta : ℝ) : ℝ :=
  ((2 * Real.pi * c)⁻¹ *
      Real.exp (-(2 * eta ^ 2) /
        (2 * (((1 - contractedBalanceTime c) / 2) ^ 2 * c)))) *
    ((2 * Real.pi)⁻¹ * Real.exp (-(balancedStripPreimageBase kappa + 2))) *
    (4 * balancedStripRadialSourceBase kappa c eta ^ 2)

theorem balancedStripDenominatorExponent_pos
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    0 < balancedStripDenominatorExponent c := by
  unfold balancedStripDenominatorExponent
  positivity [contractedBalanceTime_pos hc0 hc1]

theorem balancedStripPreimageBase_pos
    {kappa : ℝ} (hkappa : 0 < kappa) :
    0 < balancedStripPreimageBase kappa := by
  unfold balancedStripPreimageBase
  positivity

theorem balancedStripLocalScaleCoefficient_pos
    {kappa c : ℝ} (hkappa : 0 < kappa) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    0 < balancedStripLocalScaleCoefficient kappa c := by
  unfold balancedStripLocalScaleCoefficient
  positivity [balancedStripPreimageBase_pos hkappa,
    balancedStripDenominatorExponent_pos hc0 hc1]

theorem balancedStripRadialSourceBase_pos
    {kappa c eta : ℝ} (hkappa : 0 < kappa) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (heta : 0 < eta) :
    0 < balancedStripRadialSourceBase kappa c eta := by
  unfold balancedStripRadialSourceBase
  exact lt_min (by norm_num) (div_pos heta (mul_pos (by norm_num)
    (balancedStripLocalScaleCoefficient_pos hkappa hc0 hc1)))

theorem balancedStripRadialDenominatorBase_pos
    {kappa c eta : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) :
    0 < balancedStripRadialDenominatorBase kappa c eta := by
  unfold balancedStripRadialDenominatorBase
  positivity [balancedStripRadialSourceBase_pos hkappa hc0.le hc1 heta]

theorem balancedPreimageRadiusBudget_le_radial
    {kappa c : ℝ} (hkappa : 0 < kappa) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (z : ℝ × ℝ) :
    balancedPreimageRadiusBudget kappa c z ≤
      balancedStripPreimageBase kappa +
        balancedStripDenominatorExponent c * ‖z‖ ^ 2 := by
  have ht := contractedBalanceTime_pos hc0 hc1
  have hz := radiusSquared_le_two_productNormSq z
  unfold balancedPreimageRadiusBudget balancedStripPreimageBase
    balancedStripDenominatorExponent
  have hden : 0 < 4 * contractedBalanceTime c ^ 2 := by positivity
  calc
    4 + radiusSquared z / (4 * contractedBalanceTime c ^ 2) +
          3 * Real.pi / kappa ≤
        4 + (2 * ‖z‖ ^ 2) / (4 * contractedBalanceTime c ^ 2) +
          3 * Real.pi / kappa := by
      gcongr
    _ = 4 + 3 * Real.pi / kappa +
        1 / (2 * contractedBalanceTime c ^ 2) * ‖z‖ ^ 2 := by
      field_simp [ne_of_gt ht]
      ring

theorem balancedStripLocalScale_le_radial
    {kappa c : ℝ} (hkappa : 0 < kappa) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (z : ℝ × ℝ) :
    balancedStripLocalScale kappa c z ≤
      balancedStripLocalScaleCoefficient kappa c * (1 + ‖z‖ ^ 2) := by
  have hB := balancedPreimageRadiusBudget_le_radial hkappa hc0 hc1 z
  have hb := balancedStripPreimageBase_pos hkappa
  have he := balancedStripDenominatorExponent_pos hc0 hc1
  have hr : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have hkabs : |kappa| = kappa := abs_of_pos hkappa
  unfold balancedStripLocalScale
  rw [hkabs]
  unfold balancedStripLocalScaleCoefficient
  have hraw :
      4 + 12 * kappa * (1 + balancedPreimageRadiusBudget kappa c z) ≤
        4 + 12 * kappa * (1 + balancedStripPreimageBase kappa +
          balancedStripDenominatorExponent c * ‖z‖ ^ 2) := by
    have hi : 1 + balancedPreimageRadiusBudget kappa c z ≤
        1 + (balancedStripPreimageBase kappa +
          balancedStripDenominatorExponent c * ‖z‖ ^ 2) := by linarith
    have hm := add_le_add_left
      (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 12 * kappa)) 4
    calc
      4 + 12 * kappa * (1 + balancedPreimageRadiusBudget kappa c z) =
          12 * kappa * (1 + balancedPreimageRadiusBudget kappa c z) + 4 := by ring
      _ ≤ 12 * kappa * (1 + (balancedStripPreimageBase kappa +
          balancedStripDenominatorExponent c * ‖z‖ ^ 2)) + 4 := hm
      _ = 4 + 12 * kappa * (1 + balancedStripPreimageBase kappa +
          balancedStripDenominatorExponent c * ‖z‖ ^ 2) := by ring
  have htail0 : 0 ≤ 12 * kappa * balancedStripDenominatorExponent c := by
    positivity
  have hcross0 : 0 ≤
      (4 + 12 * kappa * (1 + balancedStripPreimageBase kappa)) * ‖z‖ ^ 2 := by
    positivity
  calc
    4 + 12 * kappa * (1 + balancedPreimageRadiusBudget kappa c z) ≤
        4 + 12 * kappa * (1 + balancedStripPreimageBase kappa +
          balancedStripDenominatorExponent c * ‖z‖ ^ 2) := hraw
    _ ≤ (4 + 12 * kappa * (1 + balancedStripPreimageBase kappa +
          balancedStripDenominatorExponent c)) * (1 + ‖z‖ ^ 2) := by
      nlinarith

/-- The actual source-box radius is no smaller than one fixed constant times
`(1+‖z‖²)⁻¹`. -/
theorem balancedStripRadialSourceScale_lower
    {kappa c eta : ℝ} (hkappa : 0 < kappa) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (heta : 0 < eta) (z : ℝ × ℝ) :
    balancedStripRadialSourceBase kappa c eta * (1 + ‖z‖ ^ 2)⁻¹ ≤
      balancedStripSourceScale kappa c eta z := by
  let A := balancedStripLocalScaleCoefficient kappa c
  let L := balancedStripLocalScale kappa c z
  let d0 := balancedStripRadialSourceBase kappa c eta
  have hA : 0 < A := by
    simpa [A] using balancedStripLocalScaleCoefficient_pos hkappa hc0 hc1
  have hL : 0 < L := by
    simpa [L] using balancedStripLocalScale_pos hkappa hc0 hc1 z
  have hAL : L ≤ A * (1 + ‖z‖ ^ 2) := by
    simpa [A, L] using balancedStripLocalScale_le_radial hkappa hc0 hc1 z
  have hone : 1 ≤ 1 + ‖z‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hinv0 : 0 ≤ (1 + ‖z‖ ^ 2)⁻¹ := by positivity
  have hd01 : d0 ≤ 1 := by
    dsimp [d0, balancedStripRadialSourceBase]
    exact min_le_left _ _
  have hleftOne : d0 * (1 + ‖z‖ ^ 2)⁻¹ ≤ 1 := by
    calc
      d0 * (1 + ‖z‖ ^ 2)⁻¹ ≤ 1 * (1 + ‖z‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hd01 hinv0
      _ ≤ 1 := by
        simpa using (inv_le_one₀ (by positivity : 0 < 1 + ‖z‖ ^ 2)).2 hone
  have hd0eta : d0 ≤ eta / (2 * A) := by
    dsimp [d0, balancedStripRadialSourceBase]
    exact min_le_right _ _
  have hden : 2 * L ≤ 2 * A * (1 + ‖z‖ ^ 2) := by nlinarith
  have heta0 : 0 ≤ eta := heta.le
  have hinvden : (2 * A * (1 + ‖z‖ ^ 2))⁻¹ ≤ (2 * L)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2 hden
  have hleftEta : d0 * (1 + ‖z‖ ^ 2)⁻¹ ≤ eta / (2 * L) := by
    calc
      d0 * (1 + ‖z‖ ^ 2)⁻¹ ≤
          (eta / (2 * A)) * (1 + ‖z‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hd0eta hinv0
      _ = eta * (2 * A * (1 + ‖z‖ ^ 2))⁻¹ := by
        field_simp [ne_of_gt hA]
      _ ≤ eta * (2 * L)⁻¹ := mul_le_mul_of_nonneg_left hinvden heta0
      _ = eta / (2 * L) := by rw [div_eq_mul_inv]
  unfold balancedStripSourceScale
  exact le_min hleftOne (by simpa [L] using hleftEta)

theorem balancedStripUniformDenominatorLower_toReal_formula
    {kappa c eta : ℝ} (_hkappa : 0 < kappa) (hc0 : 0 < c)
    (_hc1 : c < 1) (_heta : 0 < eta) (z : ℝ × ℝ) :
    (balancedStripUniformDenominatorLower kappa c eta z).toReal =
      ((2 * Real.pi * c)⁻¹ *
        Real.exp (-(2 * eta ^ 2) /
          (2 * (((1 - contractedBalanceTime c) / 2) ^ 2 * c)))) *
      (((2 * Real.pi)⁻¹) *
        Real.exp (-(balancedPreimageRadiusBudget kappa c z +
          2 * balancedStripSourceScale kappa c eta z ^ 2))) *
      (4 * balancedStripSourceScale kappa c eta z ^ 2) := by
  have hk : 0 ≤ (2 * Real.pi * c)⁻¹ *
      Real.exp (-(2 * eta ^ 2) /
        (2 * (((1 - contractedBalanceTime c) / 2) ^ 2 * c))) := by positivity
  have hdRaw : 0 ≤ (2 * Real.pi)⁻¹ *
      Real.exp (-(2 * (balancedPreimageRadiusBudget kappa c z +
        2 * balancedStripSourceScale kappa c eta z ^ 2 * 1 ^ 2)) / 2) := by
    positivity
  have hv : 0 ≤ 4 * balancedStripSourceScale kappa c eta z ^ 2 := by positivity
  unfold balancedStripUniformDenominatorLower balancedStripKernelLower
    localGaussianDensityLower localRadiusUpper
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hk, ENNReal.toReal_ofReal hdRaw,
    ENNReal.toReal_ofReal hv]
  ring_nf

/-- Explicit radial Gaussian lower factorization used by CM3. -/
theorem balancedStripRadialDenominatorLower_le
    {kappa c eta : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) (z : ℝ × ℝ) :
    balancedStripRadialDenominatorBase kappa c eta *
        Real.exp (-balancedStripDenominatorExponent c * ‖z‖ ^ 2) *
        (1 + ‖z‖ ^ 2)⁻¹ ^ 2 ≤
      (balancedStripUniformDenominatorLower kappa c eta z).toReal := by
  let r2 := ‖z‖ ^ 2
  let b := balancedStripDenominatorExponent c
  let B0 := balancedStripPreimageBase kappa
  let d0 := balancedStripRadialSourceBase kappa c eta
  let d := balancedStripSourceScale kappa c eta z
  have hr2 : 0 ≤ r2 := sq_nonneg _
  have hB := balancedPreimageRadiusBudget_le_radial hkappa hc0.le hc1 z
  have hdLower := balancedStripRadialSourceScale_lower
    hkappa hc0.le hc1 heta z
  have hd0 : 0 < d0 := by
    simpa [d0] using balancedStripRadialSourceBase_pos hkappa hc0.le hc1 heta
  have hd : 0 < d := by
    simpa [d] using balancedStripSourceScale_pos hkappa hc0.le hc1 heta z
  have hd1 : d ≤ 1 := by
    dsimp [d, balancedStripSourceScale]
    exact min_le_left _ _
  have hpriorExponent :
      balancedPreimageRadiusBudget kappa c z + 2 * d ^ 2 ≤
        B0 + 2 + b * r2 := by
    dsimp [B0, b, r2] at hB ⊢
    nlinarith [sq_le_sq₀ hd.le (by norm_num : (0 : ℝ) ≤ 1) |>.2 hd1]
  have hexp : Real.exp (-(B0 + 2)) * Real.exp (-b * r2) ≤
      Real.exp (-(balancedPreimageRadiusBudget kappa c z + 2 * d ^ 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hscaleSq : d0 ^ 2 * (1 + r2)⁻¹ ^ 2 ≤ d ^ 2 := by
    have hnonneg : 0 ≤ d0 * (1 + r2)⁻¹ := by positivity
    have hsquare := (sq_le_sq₀ hnonneg hd.le).2 (by simpa [d0, d, r2] using hdLower)
    simpa [mul_pow] using hsquare
  rw [balancedStripUniformDenominatorLower_toReal_formula hkappa hc0 hc1 heta]
  unfold balancedStripRadialDenominatorBase
  dsimp [B0, b, d0, d, r2] at hexp hscaleSq ⊢
  have hk0 : 0 ≤ (2 * Real.pi * c)⁻¹ *
      Real.exp (-(2 * eta ^ 2) /
        (2 * (((1 - contractedBalanceTime c) / 2) ^ 2 * c))) := by positivity
  have hp0 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc
    _ = ((2 * Real.pi * c)⁻¹ *
          Real.exp (-(2 * eta ^ 2) /
            (2 * (((1 - contractedBalanceTime c) / 2) ^ 2 * c)))) *
        ((2 * Real.pi)⁻¹ *
          (Real.exp (-(balancedStripPreimageBase kappa + 2)) *
            Real.exp (-balancedStripDenominatorExponent c * ‖z‖ ^ 2))) *
        (4 * (balancedStripRadialSourceBase kappa c eta ^ 2 *
          (1 + ‖z‖ ^ 2)⁻¹ ^ 2)) := by ring
    _ ≤ ((2 * Real.pi * c)⁻¹ *
          Real.exp (-(2 * eta ^ 2) /
            (2 * (((1 - contractedBalanceTime c) / 2) ^ 2 * c)))) *
        ((2 * Real.pi)⁻¹ *
          Real.exp (-(balancedPreimageRadiusBudget kappa c z +
            2 * balancedStripSourceScale kappa c eta z ^ 2))) *
        (4 * balancedStripSourceScale kappa c eta z ^ 2) := by
      gcongr

end

end VPSP.RadialTwistBalancedStripRadialDenominator

#print axioms VPSP.RadialTwistBalancedStripRadialDenominator.balancedStripRadialDenominatorLower_le

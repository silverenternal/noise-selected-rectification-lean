import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927

/-! Pointwise second-order atoms for the separate explicit periodic sheet. -/

namespace VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927

open Filter MeasureTheory Set Topology
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1TwoNormalGaussianMass
open VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

def sheetExponentPerturbation (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  epsilon * p.2 ^ 3 - epsilon ^ 2 * (p.2 ^ 2 + p.2 ^ 4) / 2

def sheetFirstVariation (p : ℝ × ℝ) : ℝ :=
  periodicSheetRescaledLimitDensity p * p.2 ^ 3

theorem sheetRawKernel_factorization (epsilon : ℝ) (p : ℝ × ℝ) :
    periodicSheetRescaledRawKernel epsilon p =
      periodicSheetRescaledLimitDensity p *
        Real.exp (sheetExponentPerturbation epsilon p) := by
  unfold periodicSheetRescaledRawKernel periodicSheetRescaledLimitDensity
    sheetExponentPerturbation
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem sheetExponentPerturbation_zero (p : ℝ × ℝ) :
    sheetExponentPerturbation 0 p = 0 := by
  simp [sheetExponentPerturbation]

theorem hasDerivAt_sheetExponentPerturbation_zero (p : ℝ × ℝ) :
    HasDerivAt (fun epsilon : ℝ => sheetExponentPerturbation epsilon p)
      (p.2 ^ 3) 0 := by
  have h₁ : HasDerivAt (fun epsilon : ℝ => epsilon * p.2 ^ 3)
      (p.2 ^ 3) 0 := by
    convert (hasDerivAt_id (0 : ℝ)).mul_const (p.2 ^ 3) using 1
    all_goals first | rfl | simp
  have h₂ : HasDerivAt (fun epsilon : ℝ => epsilon ^ 2 *
      ((p.2 ^ 2 + p.2 ^ 4) / 2)) 0 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
      ((p.2 ^ 2 + p.2 ^ 4) / 2) using 1
    all_goals first | rfl | simp
  convert h₁.sub h₂ using 1
  all_goals first
    | rfl
    | (funext epsilon; dsimp [sheetExponentPerturbation]; ring)
    | simp

theorem hasDerivAt_sheetRawKernel_zero (p : ℝ × ℝ) :
    HasDerivAt (fun epsilon : ℝ => periodicSheetRescaledRawKernel epsilon p)
      (sheetFirstVariation p) 0 := by
  rw [show (fun epsilon : ℝ => periodicSheetRescaledRawKernel epsilon p) =
    (fun epsilon : ℝ => periodicSheetRescaledLimitDensity p *
      Real.exp (sheetExponentPerturbation epsilon p)) by
        funext epsilon
        exact sheetRawKernel_factorization epsilon p]
  unfold sheetFirstVariation
  have h := ((Real.hasDerivAt_exp (sheetExponentPerturbation 0 p)).comp 0
    (hasDerivAt_sheetExponentPerturbation_zero p)).const_mul
      (periodicSheetRescaledLimitDensity p)
  simpa [sheetExponentPerturbation_zero] using h

theorem sheetRawKernel_difference_quotient_tendsto (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ =>
      (periodicSheetRescaledRawKernel epsilon p -
        periodicSheetRescaledLimitDensity p) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetFirstVariation p)) := by
  have h := (hasDerivAt_sheetRawKernel_zero p).tendsto_slope_zero_right
  convert h using 1
  ext epsilon
  simp [smul_eq_mul, periodicSheetRescaledRawKernel,
    periodicSheetRescaledLimitDensity, div_eq_mul_inv, mul_comm]

def sheetFirstVariationMajorant (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2) / 2) *
    (|p.2| ^ 3 * Real.exp (-(p.2 ^ 2) / 2))

theorem integrable_sheetFirstVariationMajorant :
    Integrable sheetFirstVariationMajorant volume := by
  have h₁ : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) volume := by
    convert integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ)) using 1
    ext s
    congr 1
    ring
  have h₃ : Integrable (fun u : ℝ => |u| ^ 3 * Real.exp (-(u ^ 2) / 2)) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq
      (b := (1 / 2 : ℝ)) (s := (3 : ℝ)) (by norm_num) (by norm_num)
    convert h.norm using 1
    ext u
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply congrArg₂ (· * ·)
    · change |u| ^ 3 = |u ^ ((3 : ℕ) : ℝ)|
      rw [Real.rpow_natCast]
      exact (abs_pow u 3).symm
    · congr 1
      ring
  rw [show sheetFirstVariationMajorant = fun p : ℝ × ℝ =>
      (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) p.1 *
        (fun u : ℝ => |u| ^ 3 * Real.exp (-(u ^ 2) / 2)) p.2 by rfl]
  rw [Measure.volume_eq_prod]
  exact h₁.mul_prod h₃

theorem sheetFirstVariation_le_majorant (p : ℝ × ℝ) :
    ‖sheetFirstVariation p‖ ≤ sheetFirstVariationMajorant p := by
  unfold sheetFirstVariation sheetFirstVariationMajorant
    periodicSheetRescaledLimitDensity
  rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_pow]
  calc
    (Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 * (Real.sin (Real.pi * p.1) ^ 2 + 1)) / 2)) *
        |p.2| ^ 3 =
      Real.exp (-(p.1 ^ 2) / 2) *
        (|p.2| ^ 3 * Real.exp (-(p.2 ^ 2 *
          (Real.sin (Real.pi * p.1) ^ 2 + 1)) / 2)) := by ring
    _ ≤ Real.exp (-(p.1 ^ 2) / 2) *
        (|p.2| ^ 3 * Real.exp (-(p.2 ^ 2) / 2)) := by
      apply mul_le_mul_of_nonneg_left
      · apply mul_le_mul_of_nonneg_left
        · apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg (Real.sin (Real.pi * p.1)), sq_nonneg p.2]
        · positivity
      · positivity

theorem integrable_sheetFirstVariation :
    Integrable sheetFirstVariation volume := by
  refine integrable_sheetFirstVariationMajorant.mono' ?_ ?_
  · unfold sheetFirstVariation periodicSheetRescaledLimitDensity
    fun_prop
  · exact Filter.Eventually.of_forall sheetFirstVariation_le_majorant

theorem integral_gaussian_cubic_odd_zero (b : ℝ) :
    (∫ u : ℝ, Real.exp (-(b * u ^ 2)) * u ^ 3 ∂volume) = 0 := by
  let f : ℝ → ℝ := fun u => Real.exp (-(b * u ^ 2)) * u ^ 3
  have hneg : (∫ u : ℝ, f (-u) ∂volume) = ∫ u : ℝ, f u ∂volume := by
    exact integral_neg_eq_self (f := f) volume
  have hodd : (fun u : ℝ => f (-u)) = fun u => -f u := by
    funext u
    simp [f]
    ring
  rw [hodd, integral_neg] at hneg
  change -(∫ u : ℝ, f u ∂volume) = (∫ u : ℝ, f u ∂volume) at hneg
  have hzero : (∫ u : ℝ, f u ∂volume) = 0 := by linarith
  exact hzero

theorem integral_sheetFirstVariation_eq_zero :
    (∫ p : ℝ × ℝ, sheetFirstVariation p ∂volume) = 0 := by
  rw [Measure.volume_eq_prod]
  rw [integral_prod sheetFirstVariation (by
    simpa only [Measure.volume_eq_prod] using integrable_sheetFirstVariation)]
  have hinner : ∀ s : ℝ, (∫ u : ℝ, sheetFirstVariation (s, u) ∂volume) = 0 := by
    intro s
    unfold sheetFirstVariation periodicSheetRescaledLimitDensity
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    have hnorm : (fun u : ℝ =>
        Real.exp (-(u ^ 2 * (Real.sin (Real.pi * s) ^ 2 + 1)) / 2) * u ^ 3) =
        (fun u => Real.exp (-(((Real.sin (Real.pi * s) ^ 2 + 1) / 2) * u ^ 2)) * u ^ 3) := by
      funext u
      congr 2
      ring
    rw [hnorm, integral_gaussian_cubic_odd_zero, mul_zero]
  simp [hinner]

theorem abs_exp_sub_one_le_abs_mul_exp_add_one (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * (Real.exp x + 1) := by
  by_cases hx : 0 ≤ x
  · have hexp : 1 ≤ Real.exp x := by simpa using Real.exp_le_exp.mpr hx
    have hbase := Real.add_one_le_exp (-x)
    have hmul := mul_le_mul_of_nonneg_left hbase (Real.exp_pos x).le
    have hidentity : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ Real.exp x - 1)]
    nlinarith [hmul]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx'
    have hbase := Real.add_one_le_exp x
    rw [abs_of_nonpos hx', abs_of_nonpos (by linarith : Real.exp x - 1 ≤ 0)]
    nlinarith [Real.exp_pos x]

theorem integrable_abs_pow_mul_gaussian (k : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun u : ℝ => |u| ^ k * Real.exp (-(b * u ^ 2))) volume := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := b) (s := (k : ℝ))
    hb (by exact_mod_cast (show (-1 : ℤ) < (k : ℤ) by omega))
  convert h.norm using 1
  ext u
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply congrArg₂ (· * ·)
  · change |u| ^ k = |u ^ ((k : ℕ) : ℝ)|
    rw [Real.rpow_natCast]
    exact (abs_pow u k).symm
  · congr 1
    ring

def sheetQuotientMajorant (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2) / 2) *
    ((2 * |p.2| ^ 3 + p.2 ^ 2 + |p.2| ^ 4 + 2 * |p.2|) *
      Real.exp (-(p.2 ^ 2) / 8))

theorem integrable_sheetQuotientMajorant :
    Integrable sheetQuotientMajorant volume := by
  have htangent : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) volume := by
    convert integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ)) using 1
    ext s
    congr 1
    ring
  have h₁ := integrable_abs_pow_mul_gaussian 1 (1 / 8) (by norm_num)
  have h₂ := integrable_abs_pow_mul_gaussian 2 (1 / 8) (by norm_num)
  have h₃ := integrable_abs_pow_mul_gaussian 3 (1 / 8) (by norm_num)
  have h₄ := integrable_abs_pow_mul_gaussian 4 (1 / 8) (by norm_num)
  have hnormal : Integrable (fun u : ℝ =>
      (2 * |u| ^ 3 + u ^ 2 + |u| ^ 4 + 2 * |u|) *
        Real.exp (-(u ^ 2) / 8)) volume := by
    have hsum := (((h₃.const_mul 2).add (by simpa [sq_abs, mul_comm] using h₂)).add
      h₄).add (h₁.const_mul 2)
    convert hsum using 1
    all_goals first | rfl | (funext u; dsimp; ring)
  rw [show sheetQuotientMajorant = fun p : ℝ × ℝ =>
      (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) p.1 *
      (fun u : ℝ => (2 * |u| ^ 3 + u ^ 2 + |u| ^ 4 + 2 * |u|) *
        Real.exp (-(u ^ 2) / 8)) p.2 by rfl]
  rw [Measure.volume_eq_prod]
  exact htangent.mul_prod hnormal

theorem sheetLimitDensity_nonneg_le_majorant (p : ℝ × ℝ) :
    0 ≤ periodicSheetRescaledLimitDensity p ∧
      periodicSheetRescaledLimitDensity p ≤ periodicSheetRescaledMajorant p := by
  constructor
  · unfold periodicSheetRescaledLimitDensity
    positivity
  · unfold periodicSheetRescaledLimitDensity periodicSheetRescaledMajorant
    apply mul_le_mul_of_nonneg_left
    · apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (Real.sin (Real.pi * p.1)), sq_nonneg p.2]
    · positivity

theorem sheetRawKernel_nonneg_le_majorant {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {p : ℝ × ℝ} (hp : p ∈ periodicSheetRescaledWindow epsilon) :
    0 ≤ periodicSheetRescaledRawKernel epsilon p ∧
      periodicSheetRescaledRawKernel epsilon p ≤ periodicSheetRescaledMajorant p := by
  rw [← periodicPosteriorDensity_sheet_rescaled_eq_raw hepsilon]
  simpa [periodicSheetRescaledDensity, Set.indicator_of_mem hp] using
    periodicSheetRescaledDensity_le_majorant hepsilon p

theorem sheetRawKernel_sub_limit_abs_le
    (epsilon : ℝ) (p : ℝ × ℝ) :
    |periodicSheetRescaledRawKernel epsilon p -
      periodicSheetRescaledLimitDensity p| ≤
      |sheetExponentPerturbation epsilon p| *
        (periodicSheetRescaledRawKernel epsilon p +
          periodicSheetRescaledLimitDensity p) := by
  rw [sheetRawKernel_factorization]
  have hlim := (sheetLimitDensity_nonneg_le_majorant p).1
  have hbound := abs_exp_sub_one_le_abs_mul_exp_add_one
    (sheetExponentPerturbation epsilon p)
  have hidentity : periodicSheetRescaledLimitDensity p *
      Real.exp (sheetExponentPerturbation epsilon p) - periodicSheetRescaledLimitDensity p =
      periodicSheetRescaledLimitDensity p *
        (Real.exp (sheetExponentPerturbation epsilon p) - 1) := by ring
  rw [hidentity, abs_mul, abs_of_nonneg hlim]
  calc
    periodicSheetRescaledLimitDensity p *
        |Real.exp (sheetExponentPerturbation epsilon p) - 1| ≤
      periodicSheetRescaledLimitDensity p *
        (|sheetExponentPerturbation epsilon p| *
          (Real.exp (sheetExponentPerturbation epsilon p) + 1)) :=
      mul_le_mul_of_nonneg_left hbound hlim
    _ = |sheetExponentPerturbation epsilon p| *
        (periodicSheetRescaledLimitDensity p *
          Real.exp (sheetExponentPerturbation epsilon p) +
          periodicSheetRescaledLimitDensity p) := by ring

theorem sheetExponentPerturbation_abs_div_le {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1) (p : ℝ × ℝ) :
    |sheetExponentPerturbation epsilon p| / epsilon ≤
      |p.2| ^ 3 + (p.2 ^ 2 + |p.2| ^ 4) / 2 := by
  have hepssq : epsilon ^ 2 ≤ epsilon := by nlinarith
  have htri := abs_sub_le (epsilon * p.2 ^ 3) 0
    (epsilon ^ 2 * (p.2 ^ 2 + p.2 ^ 4) / 2)
  have hnonneg : 0 ≤ p.2 ^ 2 + p.2 ^ 4 := by positivity
  have hpow4 : p.2 ^ 4 = |p.2| ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ p.2 ^ 4)]
  simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hepsilon,
    abs_pow, abs_div, abs_of_nonneg hnonneg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  rw [hpow4] at htri
  unfold sheetExponentPerturbation
  rw [hpow4]
  apply (div_le_iff₀ hepsilon).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hepssq) hnonneg]

theorem sheetQuotientMajorant_eq (p : ℝ × ℝ) :
    sheetQuotientMajorant p =
      (2 * |p.2| ^ 3 + p.2 ^ 2 + |p.2| ^ 4 + 2 * |p.2|) *
        periodicSheetRescaledMajorant p := by
  unfold sheetQuotientMajorant periodicSheetRescaledMajorant
  ring

theorem sheetRawDifferenceQuotient_le_majorant
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ periodicSheetRescaledWindow epsilon) :
    |(periodicSheetRescaledRawKernel epsilon p -
      periodicSheetRescaledLimitDensity p) / epsilon| ≤
        sheetQuotientMajorant p := by
  let B := periodicSheetRescaledMajorant p
  let A := |p.2| ^ 3 + (p.2 ^ 2 + |p.2| ^ 4) / 2
  have hraw := (sheetRawKernel_nonneg_le_majorant hepsilon hp).2
  have hlim := (sheetLimitDensity_nonneg_le_majorant p).2
  have hsum : periodicSheetRescaledRawKernel epsilon p +
      periodicSheetRescaledLimitDensity p ≤ 2 * B := by dsimp [B]; linarith
  have hsum_nonneg : 0 ≤ periodicSheetRescaledRawKernel epsilon p +
      periodicSheetRescaledLimitDensity p := by
    exact add_nonneg (sheetRawKernel_nonneg_le_majorant hepsilon hp).1
      (sheetLimitDensity_nonneg_le_majorant p).1
  have hpoly : |sheetExponentPerturbation epsilon p| / epsilon ≤ A :=
    sheetExponentPerturbation_abs_div_le hepsilon hepsilon_one p
  have hsub := sheetRawKernel_sub_limit_abs_le epsilon p
  have hdiv : |periodicSheetRescaledRawKernel epsilon p -
      periodicSheetRescaledLimitDensity p| / epsilon ≤
      (|sheetExponentPerturbation epsilon p| / epsilon) *
        (periodicSheetRescaledRawKernel epsilon p +
          periodicSheetRescaledLimitDensity p) := by
    have h := div_le_div_of_nonneg_right hsub hepsilon.le
    calc
      |periodicSheetRescaledRawKernel epsilon p -
          periodicSheetRescaledLimitDensity p| / epsilon ≤
          (|sheetExponentPerturbation epsilon p| *
            (periodicSheetRescaledRawKernel epsilon p +
              periodicSheetRescaledLimitDensity p)) / epsilon := h
      _ = _ := by ring
  have hbound := mul_le_mul hpoly hsum hsum_nonneg
    (by dsimp [A]; positivity)
  rw [abs_div, abs_of_pos hepsilon, sheetQuotientMajorant_eq]
  calc
    |periodicSheetRescaledRawKernel epsilon p -
        periodicSheetRescaledLimitDensity p| / epsilon ≤
      (|sheetExponentPerturbation epsilon p| / epsilon) *
        (periodicSheetRescaledRawKernel epsilon p +
          periodicSheetRescaledLimitDensity p) := hdiv
    _ ≤ A * (2 * B) := hbound
    _ ≤ (2 * |p.2| ^ 3 + p.2 ^ 2 + |p.2| ^ 4 + 2 * |p.2|) *
        periodicSheetRescaledMajorant p := by
      dsimp [A, B]
      have hB : 0 ≤ periodicSheetRescaledMajorant p := by
        unfold periodicSheetRescaledMajorant
        positivity
      nlinarith [mul_nonneg (abs_nonneg p.2) hB]

def sheetDifferenceQuotient (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (periodicSheetRescaledDensity epsilon p - periodicSheetRescaledLimitDensity p) / epsilon

theorem sheetDifferenceQuotient_le_majorant
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (p : ℝ × ℝ) :
    ‖sheetDifferenceQuotient epsilon p‖ ≤ sheetQuotientMajorant p := by
  by_cases hp : p ∈ periodicSheetRescaledWindow epsilon
  · rw [Real.norm_eq_abs]
    unfold sheetDifferenceQuotient periodicSheetRescaledDensity
    rw [Set.indicator_of_mem hp,
      periodicPosteriorDensity_sheet_rescaled_eq_raw hepsilon]
    exact sheetRawDifferenceQuotient_le_majorant hepsilon hepsilon_one hp
  · have htail : 1 / epsilon ≤ 2 * |p.2| := by
      change ¬ |epsilon * p.2| ≤ 1 / 2 at hp
      have hstrict : 1 / 2 < epsilon * |p.2| := by
        simpa [abs_mul, abs_of_pos hepsilon] using (lt_of_not_ge hp)
      apply (div_le_iff₀ hepsilon).mpr
      nlinarith
    have hlim := sheetLimitDensity_nonneg_le_majorant p
    have hB : 0 ≤ periodicSheetRescaledMajorant p := by
      unfold periodicSheetRescaledMajorant
      positivity
    rw [Real.norm_eq_abs]
    unfold sheetDifferenceQuotient periodicSheetRescaledDensity
    rw [Set.indicator_of_notMem hp, zero_sub, abs_div,
      abs_neg, abs_of_nonneg hlim.1, abs_of_pos hepsilon,
      sheetQuotientMajorant_eq]
    calc
      periodicSheetRescaledLimitDensity p / epsilon ≤
          periodicSheetRescaledMajorant p / epsilon :=
        div_le_div_of_nonneg_right hlim.2 hepsilon.le
      _ = (1 / epsilon) * periodicSheetRescaledMajorant p := by ring
      _ ≤ (2 * |p.2|) * periodicSheetRescaledMajorant p :=
        mul_le_mul_of_nonneg_right htail hB
      _ ≤ (2 * |p.2| ^ 3 + p.2 ^ 2 + |p.2| ^ 4 + 2 * |p.2|) *
          periodicSheetRescaledMajorant p := by
        apply mul_le_mul_of_nonneg_right _ hB
        nlinarith [sq_nonneg p.2, pow_nonneg (abs_nonneg p.2) 3,
          pow_nonneg (abs_nonneg p.2) 4]

theorem sheetDifferenceQuotient_tendsto (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => sheetDifferenceQuotient epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetFirstVariation p)) := by
  have hwindow : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      p ∈ periodicSheetRescaledWindow epsilon := by
    have hzero : Tendsto (fun epsilon : ℝ => epsilon * p.2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)).mul tendsto_const_nhds
    have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        |epsilon * p.2| < 1 / 2 := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hzero)
        (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hsmall] with epsilon hepsilon
    exact le_of_lt hepsilon
  have hidentity : (fun epsilon : ℝ => sheetDifferenceQuotient epsilon p) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => (periodicSheetRescaledRawKernel epsilon p -
        periodicSheetRescaledLimitDensity p) / epsilon) := by
    filter_upwards [hwindow, self_mem_nhdsWithin] with epsilon hp hepsilon
    unfold sheetDifferenceQuotient periodicSheetRescaledDensity
    rw [Set.indicator_of_mem hp]
    rw [periodicPosteriorDensity_sheet_rescaled_eq_raw hepsilon]
  exact (sheetRawKernel_difference_quotient_tendsto p).congr' hidentity.symm

theorem sheetDifferenceQuotient_integral_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, sheetDifferenceQuotient epsilon p ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hDCT : Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, sheetDifferenceQuotient epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, sheetFirstVariation p ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence sheetQuotientMajorant
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      have hpos : 0 < epsilon := hepsilon
      unfold sheetDifferenceQuotient
      exact ((integrable_periodicSheetRescaledDensity hpos).sub
        integrable_periodicSheetRescaledLimitDensity).div_const epsilon |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)]
        with epsilon hepsilon hepsilon_one
      have hpos : 0 < epsilon := hepsilon
      exact Filter.Eventually.of_forall fun p =>
        sheetDifferenceQuotient_le_majorant hpos hepsilon_one p
    · exact integrable_sheetQuotientMajorant
    · exact Filter.Eventually.of_forall sheetDifferenceQuotient_tendsto
  simpa only [integral_sheetFirstVariation_eq_zero] using hDCT

theorem integral_sheetDifferenceQuotient_eq {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ p : ℝ × ℝ, sheetDifferenceQuotient epsilon p ∂volume) =
      ((∫ p : ℝ × ℝ, periodicSheetRescaledDensity epsilon p ∂volume) -
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume) / epsilon := by
  unfold sheetDifferenceQuotient
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,
    integral_sub (integrable_periodicSheetRescaledDensity hepsilon)
      integrable_periodicSheetRescaledLimitDensity]

/-- The sheet cell of the separate explicit atlas has zero second-order
coefficient after its proved first-order contribution is removed. -/
theorem periodicExplicitGaussianSheetCell_secondOrder_remainder_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      (periodicExplicitGaussianCellMass epsilon 0 -
        epsilon * (standardGaussianNormalizingConstant 2 *
          ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) /
          epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlimit := (sheetDifferenceQuotient_integral_tendsto_zero.const_mul
    (standardGaussianNormalizingConstant 2))
  have hidentity : (fun epsilon : ℝ =>
      (periodicExplicitGaussianCellMass epsilon 0 -
        epsilon * (standardGaussianNormalizingConstant 2 *
          ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) /
          epsilon ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, sheetDifferenceQuotient epsilon p ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [periodicExplicitGaussianCellMass_eq_P1Cell,
      show periodicTubeCell 0 0 = periodicSheetTube by rfl,
      periodicSheetTube_integral_eq_epsilon_mul_periodicSheetRescaledDensity hpos,
      integral_sheetDifferenceQuotient_eq hpos]
    field_simp [ne_of_gt hpos]
  simpa using hlimit.congr' hidentity.symm

#print axioms VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927.periodicExplicitGaussianSheetCell_secondOrder_remainder_tendsto_zero

#print axioms VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927.integral_sheetFirstVariation_eq_zero

#print axioms VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927.sheetRawKernel_difference_quotient_tendsto

end
end VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927

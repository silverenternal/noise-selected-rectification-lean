import Research.NoiseSelectedRectification.RadialTwistBalancedStripQuotient

/-!
# Nondegenerate parameter selection for the balance strip

This file proves that the width, target-separation strength, and Gaussian
exponent slack required by the strip quotient can be selected from the
physical parameters.  It does not assume the quotient bound itself.
-/

namespace VPSP.RadialTwistBalancedStripParameterSelection

open Set
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistBalancedStripDenominator

noncomputable section

def balancedCanonicalTubeWidth (kappa : ℝ) : ℝ :=
  min 1 (Real.pi / (2 * kappa))

theorem balancedCanonicalTubeWidth_pos
    {kappa : ℝ} (hkappa : 0 < kappa) :
    0 < balancedCanonicalTubeWidth kappa := by
  unfold balancedCanonicalTubeWidth
  exact lt_min (by norm_num) (by positivity)

theorem balancedCanonicalTubeWidth_le_four
    (kappa : ℝ) : balancedCanonicalTubeWidth kappa ≤ 4 :=
  (min_le_left _ _).trans (by norm_num)

theorem balancedCanonicalTubeWidth_cover
    {kappa : ℝ} (hkappa : 0 < kappa) :
    kappa * balancedCanonicalTubeWidth kappa ≤ Real.pi := by
  have hw := min_le_right (1 : ℝ) (Real.pi / (2 * kappa))
  have hmul := mul_le_mul_of_nonneg_left hw hkappa.le
  calc
    kappa * balancedCanonicalTubeWidth kappa ≤
        kappa * (Real.pi / (2 * kappa)) := hmul
    _ = Real.pi / 2 := by field_simp [ne_of_gt hkappa]
    _ ≤ Real.pi := by linarith [Real.pi_pos]

theorem balancedCanonicalTubeWidth_disjoint
    {kappa : ℝ} (hkappa : 0 < kappa) :
    2 * balancedCanonicalTubeWidth kappa < 2 * Real.pi / kappa := by
  have hw := min_le_right (1 : ℝ) (Real.pi / (2 * kappa))
  have hhalf : Real.pi / (2 * kappa) < Real.pi / kappa := by
    have hq : 0 < Real.pi / kappa := by positivity
    have heq : Real.pi / (2 * kappa) = (Real.pi / kappa) / 2 := by
      field_simp [ne_of_gt hkappa]
    rw [heq]
    linarith
  calc
    2 * balancedCanonicalTubeWidth kappa ≤
        2 * (Real.pi / (2 * kappa)) :=
      mul_le_mul_of_nonneg_left hw (by norm_num)
    _ < 2 * (Real.pi / kappa) := by nlinarith
    _ = 2 * Real.pi / kappa := by ring

theorem sin_canonicalTubeWidth_pos
    {kappa : ℝ} (hkappa : 0 < kappa) :
    0 < Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos hkappa (balancedCanonicalTubeWidth_pos hkappa))
      (by norm_num)
  · have hcover := balancedCanonicalTubeWidth_cover hkappa
    linarith [Real.pi_pos]

/-- Time-independent positive lower bound for the retained good-phase radial
coefficient on the quantitative strip. -/
def balancedStripPhaseCoefficientLower (kappa c : ℝ) : ℝ :=
  Real.sqrt (ouRetainedScale c * contractedBalanceTime c *
    (1 - contractedBalanceTime c) / 2) *
  Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2)

theorem balancedStripPhaseCoefficientLower_pos
    {kappa c : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c) (hc1 : c < 1) :
    0 < balancedStripPhaseCoefficientLower kappa c := by
  have hs : 0 < ouRetainedScale c := by
    unfold ouRetainedScale
    exact Real.sqrt_pos.2 (by linarith)
  have ht := contractedBalanceTime_pos hc0.le hc1
  have ht1 := contractedBalanceTime_lt_one hc0.le hc1
  unfold balancedStripPhaseCoefficientLower
  exact mul_pos (Real.sqrt_pos.2 (by positivity))
    (sin_canonicalTubeWidth_pos hkappa)

theorem balancedStripPhaseCoefficientLower_le
    {kappa c eta t : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (_heta : 0 < eta) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (z : ℝ × ℝ)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z) :
    balancedStripPhaseCoefficientLower kappa c ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2) := by
  let tstar := contractedBalanceTime c
  have htimeCore : |t - tstar| ≤
      min (tstar / 2) ((1 - tstar) / 2) :=
    htime.trans (min_le_left _ _)
  have htimeLeft : |t - tstar| ≤ tstar / 2 :=
    htimeCore.trans (min_le_left _ _)
  have htimeRight : |t - tstar| ≤ (1 - tstar) / 2 :=
    htimeCore.trans (min_le_right _ _)
  have htLower : tstar / 2 ≤ t := by
    have hraw : -(tstar / 2) ≤ t - tstar :=
      (neg_le_of_abs_le htimeLeft)
    linarith
  have hgapLower : (1 - tstar) / 2 ≤ 1 - t := by
    have hraw : t - tstar ≤ (1 - tstar) / 2 :=
      (le_of_abs_le htimeRight)
    linarith
  have hs : 0 < ouRetainedScale c := by
    unfold ouRetainedScale
    exact Real.sqrt_pos.2 (by linarith)
  have htstar := contractedBalanceTime_pos hc0.le hc1
  have hgapstar : 0 < 1 - tstar := by
    linarith [contractedBalanceTime_lt_one hc0.le hc1]
  have henergy : ouRetainedScale c * tstar * (1 - tstar) / 2 ≤
      2 * contractedIdentityCoefficient c t * t := by
    unfold contractedIdentityCoefficient
    have ht0 : 0 ≤ t := ht.1
    have hgap0 : 0 ≤ 1 - t := by linarith [ht.2]
    have hgapstar0 : 0 ≤ (1 - tstar) / 2 := by positivity
    have hprod := mul_le_mul htLower hgapLower hgapstar0 ht0
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt henergy
  exact mul_le_mul_of_nonneg_right hsqrt
    (Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos hkappa (balancedCanonicalTubeWidth_pos hkappa)) (by norm_num))
      (by have := balancedCanonicalTubeWidth_cover hkappa; linarith [Real.pi_pos])).le

/-- For every desired denominator exponent coefficient `b`, one source scale
simultaneously enforces target separation and strict numerator exponent
slack throughout the strip. -/
theorem exists_balancedStripSourceScale_with_strength_and_slack
    {kappa c eta t b : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (z : ℝ × ℝ)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z) (hb : 0 ≤ b) :
    ∃ S : ℝ, 0 < S ∧
      2 ≤ Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2) * S ∧
      b < S ^ 2 / 2 := by
  let lambda0 := balancedStripPhaseCoefficientLower kappa c
  let S := max (2 / lambda0) (2 * b + 2)
  have hlambda0 : 0 < lambda0 := by
    dsimp [lambda0]
    exact balancedStripPhaseCoefficientLower_pos hkappa hc0 hc1
  have hlambda := balancedStripPhaseCoefficientLower_le
    hkappa hc0 hc1 heta ht z htime
  have hSfirst : 2 / lambda0 ≤ S := le_max_left _ _
  have hSsecond : 2 * b + 2 ≤ S := le_max_right _ _
  have hS : 0 < S := (by positivity : 0 < 2 / lambda0).trans_le hSfirst
  refine ⟨S, hS, ?_, ?_⟩
  · calc
      2 = lambda0 * (2 / lambda0) := by field_simp [ne_of_gt hlambda0]
      _ ≤ lambda0 * S := mul_le_mul_of_nonneg_left hSfirst hlambda0.le
      _ ≤ (Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
          Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2)) * S :=
        mul_le_mul_of_nonneg_right hlambda hS.le
  · have hlarge : 2 * b + 2 ≤ S := hSsecond
    nlinarith [sq_nonneg S]

/-- Uniform-quantifier form needed by CM3: `S` is selected before the strip
time and observation.  The requested separation strength `q` may be chosen
as large as the later numerator/denominator exponent comparison requires. -/
theorem exists_balancedStripSourceScale_uniform
    {kappa c b q : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (hb : 0 ≤ b) :
    ∃ S : ℝ, 0 < S ∧ b < S ^ 2 / 2 ∧
      ∀ (eta t : ℝ) (z : ℝ × ℝ), 0 < eta →
        t ∈ Set.Ico (0 : ℝ) 1 →
        |t - contractedBalanceTime c| ≤
          balancedStripTimeRadius kappa c eta z →
        q ≤ Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
          Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2) * S := by
  let lambda0 := balancedStripPhaseCoefficientLower kappa c
  let S := max (q / lambda0) (2 * b + 2)
  have hlambda0 : 0 < lambda0 := by
    dsimp [lambda0]
    exact balancedStripPhaseCoefficientLower_pos hkappa hc0 hc1
  have hSfirst : q / lambda0 ≤ S := le_max_left _ _
  have hSsecond : 2 * b + 2 ≤ S := le_max_right _ _
  have hS : 0 < S := by nlinarith
  refine ⟨S, hS, ?_, ?_⟩
  · nlinarith [sq_nonneg S]
  · intro eta t z heta ht htime
    have hlambda := balancedStripPhaseCoefficientLower_le
      hkappa hc0 hc1 heta ht z htime
    calc
      q = lambda0 * (q / lambda0) := by
        field_simp [ne_of_gt hlambda0]
      _ ≤ lambda0 * S := mul_le_mul_of_nonneg_left hSfirst hlambda0.le
      _ ≤ (Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
          Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2)) * S :=
        mul_le_mul_of_nonneg_right hlambda hS.le

end

end VPSP.RadialTwistBalancedStripParameterSelection

#print axioms VPSP.RadialTwistBalancedStripParameterSelection.exists_balancedStripSourceScale_with_strength_and_slack
#print axioms VPSP.RadialTwistBalancedStripParameterSelection.exists_balancedStripSourceScale_uniform

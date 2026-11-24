import Research.NoiseSelectedRectification.N3ProfileWeightedSheetDifferenceQuotient20260927

/-! A quantitative common normal-trace remainder for ambient observables.
This is the missing pointwise ingredient for uniform ambient first variation
on classes with a common C¹,¹ normal modulus. -/

namespace VPSP.N3ProfileUniformNormalTaylorRemainder20260927

open MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927

noncomputable section

def sheetQuotientMomentMajorant (p : ℝ × ℝ) : ℝ :=
  |p.2| * sheetQuotientMajorant p

theorem integrable_sheetQuotientMomentMajorant :
    Integrable sheetQuotientMomentMajorant volume := by
  have htangent : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) volume := by
    convert integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ)) using 1
    ext s
    congr 1
    ring
  have h₂ := integrable_abs_pow_mul_gaussian 2 (1 / 8) (by norm_num)
  have h₃ := integrable_abs_pow_mul_gaussian 3 (1 / 8) (by norm_num)
  have h₄ := integrable_abs_pow_mul_gaussian 4 (1 / 8) (by norm_num)
  have h₅ := integrable_abs_pow_mul_gaussian 5 (1 / 8) (by norm_num)
  have hnormal : Integrable (fun u : ℝ =>
      (2 * |u| ^ 4 + |u| ^ 3 + |u| ^ 5 + 2 * |u| ^ 2) *
        Real.exp (-(u ^ 2) / 8)) volume := by
    have hsum := (((h₄.const_mul 2).add h₃).add h₅).add (h₂.const_mul 2)
    convert hsum using 1
    all_goals first | rfl | (funext u; dsimp; ring_nf)
  have heq : sheetQuotientMomentMajorant = fun p : ℝ × ℝ =>
      (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) p.1 *
        (fun u : ℝ =>
          (2 * |u| ^ 4 + |u| ^ 3 + |u| ^ 5 + 2 * |u| ^ 2) *
            Real.exp (-(u ^ 2) / 8)) p.2 := by
    funext p
    unfold sheetQuotientMomentMajorant sheetQuotientMajorant
    simp_rw [← sq_abs p.2]
    ring
  rw [heq, Measure.volume_eq_prod]
  exact htangent.mul_prod hnormal

/-- A common quadratic normal Taylor remainder gives an integrable-kernel
pointwise bound for the difference between the actual rescaled normal
difference quotient and the derivative trace. -/
theorem normal_trace_remainder_le_sheetQuotientMajorant
    (profile : PeriodicSimpleRootProfile)
    (f : ℝ × ℝ → ℝ) (df : ℝ → ℝ) (K : ℝ)
    (hK : 0 ≤ K)
    (hTaylor : ∀ s h : ℝ,
      |f (s, h) - f (s, 0) - h * df s| ≤ K * h ^ 2)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    |sheetLimit profile p *
      ((f (p.1, ε * p.2) - f (p.1, 0)) / ε - p.2 * df p.1)| ≤
      K * ε * sheetQuotientMajorant p := by
  have hlim := sheetLimit_nonneg_le_gaussian profile p
  have hG : 0 ≤ periodicSheetRescaledMajorant p := by
    unfold periodicSheetRescaledMajorant
    positivity
  have hQ : p.2 ^ 2 * periodicSheetRescaledMajorant p ≤
      sheetQuotientMajorant p := by
    rw [sheetQuotientMajorant_eq]
    apply mul_le_mul_of_nonneg_right _ hG
    nlinarith [sq_nonneg (|p.2|), pow_nonneg (abs_nonneg p.2) 3,
      pow_nonneg (abs_nonneg p.2) 4, abs_nonneg p.2]
  have hnum := hTaylor p.1 (ε * p.2)
  have hdiff : |(f (p.1, ε * p.2) - f (p.1, 0)) / ε -
      p.2 * df p.1| ≤ K * ε * p.2 ^ 2 := by
    have heq : (f (p.1, ε * p.2) - f (p.1, 0)) / ε -
        p.2 * df p.1 =
        (f (p.1, ε * p.2) - f (p.1, 0) -
          (ε * p.2) * df p.1) / ε := by
      field_simp [hε.ne']
    rw [heq, abs_div, abs_of_pos hε]
    calc
      _ ≤ (K * (ε * p.2) ^ 2) / ε :=
        div_le_div_of_nonneg_right hnum hε.le
      _ = K * ε * p.2 ^ 2 := by field_simp [hε.ne']
  rw [abs_mul, abs_of_nonneg hlim.1]
  calc
    sheetLimit profile p *
        |(f (p.1, ε * p.2) - f (p.1, 0)) / ε -
          p.2 * df p.1| ≤
      periodicSheetRescaledMajorant p * (K * ε * p.2 ^ 2) := by
        apply mul_le_mul hlim.2 hdiff
        · exact abs_nonneg _
        · exact hG
    _ = K * ε * (p.2 ^ 2 * periodicSheetRescaledMajorant p) := by ring
    _ ≤ K * ε * sheetQuotientMajorant p :=
      mul_le_mul_of_nonneg_left hQ (mul_nonneg hK hε.le)

/-- One test-independent normal Taylor constant gives a finite integrated
error bound for the limiting rescaled sheet kernel's normal trace. -/
theorem normal_trace_integral_error_le
    (profile : PeriodicSimpleRootProfile)
    (f : ℝ × ℝ → ℝ) (df : ℝ → ℝ) (K : ℝ)
    (hf : Continuous f) (hdf : Continuous df) (hK : 0 ≤ K)
    (hTaylor : ∀ s h : ℝ,
      |f (s, h) - f (s, 0) - h * df s| ≤ K * h ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    |∫ p : ℝ × ℝ,
      sheetLimit profile p *
        ((f (p.1, ε * p.2) - f (p.1, 0)) / ε -
          p.2 * df p.1) ∂volume| ≤
      K * ε * ∫ p : ℝ × ℝ, sheetQuotientMajorant p ∂volume := by
  let r : ℝ × ℝ → ℝ := fun p =>
    sheetLimit profile p *
      ((f (p.1, ε * p.2) - f (p.1, 0)) / ε -
        p.2 * df p.1)
  have hrcont : Continuous r := by
    unfold r sheetLimit VPSP.N2ProfileClassFGeometry20260927.sheetScaledKernel
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  have hr : Integrable r volume := by
    apply (integrable_sheetQuotientMajorant.const_mul (K * ε)).mono'
      hrcont.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs, r] using
        normal_trace_remainder_le_sheetQuotientMajorant
          profile f df K hK hTaylor hε p
  calc
    |∫ p : ℝ × ℝ, r p ∂volume| ≤
        ∫ p : ℝ × ℝ, |r p| ∂volume := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm r
    _ ≤ ∫ p : ℝ × ℝ,
        K * ε * sheetQuotientMajorant p ∂volume := by
      apply integral_mono hr.abs
        (integrable_sheetQuotientMajorant.const_mul (K * ε))
      intro p
      exact normal_trace_remainder_le_sheetQuotientMajorant
        profile f df K hK hTaylor hε p
    _ = K * ε * ∫ p : ℝ × ℝ, sheetQuotientMajorant p ∂volume := by
      rw [integral_const_mul]

end
end VPSP.N3ProfileUniformNormalTaylorRemainder20260927

#print axioms VPSP.N3ProfileUniformNormalTaylorRemainder20260927.normal_trace_remainder_le_sheetQuotientMajorant
#print axioms VPSP.N3ProfileUniformNormalTaylorRemainder20260927.normal_trace_integral_error_le
#print axioms VPSP.N3ProfileUniformNormalTaylorRemainder20260927.integrable_sheetQuotientMomentMajorant

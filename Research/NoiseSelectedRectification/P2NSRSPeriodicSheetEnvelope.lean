import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetPivotCramer
import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetTaylor
import Research.NoiseSelectedRectification.P2NSRSPeriodicBudgetGeometry

/-!
# Pointwise live `G_q` envelope on the periodic noncompact sheet

This file closes all non-measure-theoretic factors in the sheet contribution.
It deliberately stops before a Hausdorff parameterization theorem: the result
is a literal pointwise domination for the project-defined integrand, which is
the exact input the remaining one-dimensional measure calculation must use.
-/

namespace VPSP.P2NSRSPeriodicSheetEnvelope

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSPeriodicSheetTaylor
open VPSP.P2NSRSPeriodicSheetPivotCramer
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- The exact ambient Gaussian factor on the sheet is dominated by the usual
one-dimensional Gaussian in its literal sheet coordinate. -/
theorem periodicSheet_gaussianWeight_le_realGaussian (s : ℝ) :
    periodicNSRSSkeleton.gaussianWeight (pairToPlane (periodicSheetPoint s)) ≤
      Real.exp (-(s ^ 2) / 2) := by
  unfold NSRSFibreSkeleton.gaussianWeight
  have hcoord := abs_planeToPair_fst_le_norm (pairToPlane (periodicSheetPoint s))
  rw [planeToPair_pairToPlane, periodicSheetPoint] at hcoord
  have hsq_abs : |s| ^ 2 ≤ ‖pairToPlane (periodicSheetPoint s)‖ ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hcoord
  have hsq : s ^ 2 ≤ ‖pairToPlane (periodicSheetPoint s)‖ ^ 2 := by
    simpa [sq_abs] using hsq_abs
  apply Real.exp_le_exp.mpr
  linarith

/-- The canonical sheet Taylor remainder has an explicit global numerator
bound. -/
theorem periodicSheet_canonicalTaylorRemainder_add_one_le_eighteen (s : ℝ) :
    canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicSheetPoint s)) + 1 ≤ 18 := by
  have h := periodicSheet_canonicalTaylorRemainder_le_17 s
  linarith

/-- First Cramer/Taylor ratio in the literal sheet integrand. -/
theorem periodicSheet_remainder_div_gluedCramerScale_le_fifty_four (s : ℝ) :
    (canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicSheetPoint s)) + 1) /
      gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicSheetPoint s)) ≤ 54 := by
  have hs := one_third_le_periodicSheet_gluedCramerScale_global s
  have hspos : 0 < gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicSheetPoint s)) := lt_of_lt_of_le (by norm_num) hs
  rw [div_le_iff₀ hspos]
  calc
    canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicSheetPoint s)) + 1 ≤ 18 :=
      periodicSheet_canonicalTaylorRemainder_add_one_le_eighteen s
    _ ≤ 54 * gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicSheetPoint s)) := by nlinarith

/-- Squared-scale Cramer/Taylor ratio in the literal sheet integrand. -/
theorem periodicSheet_remainder_div_gluedCramerScale_sq_le_one_sixty_two (s : ℝ) :
    (canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicSheetPoint s)) + 1) /
      gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicSheetPoint s)) ^ 2 ≤ 162 := by
  have hs := one_third_le_periodicSheet_gluedCramerScale_global s
  have hspos : 0 < gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicSheetPoint s)) := lt_of_lt_of_le (by norm_num) hs
  have hsq : (1 / 9 : ℝ) ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicSheetPoint s)) ^ 2 := by
    nlinarith [sq_nonneg (gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicSheetPoint s)) - (1 / 3 : ℝ))]
  rw [div_le_iff₀ (sq_pos_of_pos hspos)]
  calc
    canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicSheetPoint s)) + 1 ≤ 18 :=
      periodicSheet_canonicalTaylorRemainder_add_one_le_eighteen s
    _ ≤ 162 * gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicSheetPoint s)) ^ 2 := by nlinarith

/-- The project-defined usable radius has a uniform sheet lower bound.  The
two minimum branches are respectively the canonical window and the literal
Cramer-over-remainder expression. -/
theorem periodicSheet_closedGridUsableRadius_ge_inv_one_zero_eight (s : ℝ) :
    ((108 : ℝ)⁻¹) ≤ closedGridDerivedUsableRadius periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicSheetPoint s)) := by
  unfold closedGridDerivedUsableRadius
  dsimp
  apply le_min
  · calc
      ((108 : ℝ)⁻¹) ≤ ((17 : ℝ)⁻¹) := by norm_num
      _ ≤ canonicalClosedTaylorWindow periodicNSRSSkeleton
          (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
            periodicNSRSSkeleton_contDiff)
          (pairToPlane (periodicSheetPoint s)) :=
        periodicSheet_canonicalTaylorWindow_ge_inv_17 s
  · have hK := periodicSheet_canonicalTaylorRemainder_add_one_le_eighteen s
    have hdenom_pos : 0 < 2 *
        (canonicalClosedTaylorRemainder periodicNSRSSkeleton
          (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
            periodicNSRSSkeleton_contDiff)
          (pairToPlane (periodicSheetPoint s)) + 1) := by
      have hbase := one_le_canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicSheetPoint s))
      positivity
    rw [le_div_iff₀ hdenom_pos]
    calc
      ((108 : ℝ)⁻¹) * (2 *
          (canonicalClosedTaylorRemainder periodicNSRSSkeleton
            (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
              periodicNSRSSkeleton_contDiff)
            (pairToPlane (periodicSheetPoint s)) + 1)) ≤
          ((108 : ℝ)⁻¹) * (2 * 18) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hK (by norm_num)) (by positivity)
      _ = ((3 : ℝ)⁻¹) := by norm_num
      _ ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicSheetPoint s)) :=
        one_third_le_periodicSheet_gluedCramerScale_global s

/-- Reciprocal radius bound used by the live `G_q` field. -/
theorem periodicSheet_closedGridUsableRadius_inv_le_one_zero_eight (s : ℝ) :
    (closedGridDerivedUsableRadius periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicSheetPoint s)))⁻¹ ≤ 108 := by
  have hr := periodicSheet_closedGridUsableRadius_ge_inv_one_zero_eight s
  have hrpos : 0 < closedGridDerivedUsableRadius periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicSheetPoint s)) :=
    lt_of_lt_of_le (by norm_num) hr
  rw [inv_le_iff_one_le_mul₀ hrpos]
  nlinarith

/-- Uniform bound for the non-Gaussian bracket of the actual sheet `G_q`
field.  All constants come from the live least Taylor selector and live
Borel Cramer scale proved above. -/
theorem periodicSheet_closedGridGqBracket_le (q : ℕ) (s : ℝ) :
    1 +
      (closedGridDerivedUsableRadius periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff (pairToPlane (periodicSheetPoint s)))⁻¹ ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicSheetPoint s)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicSheetPoint s))) ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicSheetPoint s)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicSheetPoint s)) ^ 2) ^ q ≤
      1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q := by
  have hr := periodicSheet_closedGridUsableRadius_inv_le_one_zero_eight s
  have hc := periodicSheet_remainder_div_gluedCramerScale_le_fifty_four s
  have hc2 := periodicSheet_remainder_div_gluedCramerScale_sq_le_one_sixty_two s
  have hsigma : 0 ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicSheetPoint s)) :=
    (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹).trans
      (one_third_le_periodicSheet_gluedCramerScale_global s)
  have hK : 0 ≤ canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicSheetPoint s)) + 1 := by
    have hbase := one_le_canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicSheetPoint s))
    linarith
  have hrad : 0 ≤ (closedGridDerivedUsableRadius periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicSheetPoint s)))⁻¹ := by
    exact inv_nonneg.mpr (le_trans (by norm_num : (0 : ℝ) ≤ (108 : ℝ)⁻¹)
      (periodicSheet_closedGridUsableRadius_ge_inv_one_zero_eight s))
  have hc_nonneg : 0 ≤ (canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicSheetPoint s)) + 1) /
      gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicSheetPoint s)) := div_nonneg hK hsigma
  have hc2_nonneg : 0 ≤ (canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicSheetPoint s)) + 1) /
      gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicSheetPoint s)) ^ 2 :=
    div_nonneg hK (sq_nonneg _)
  have hrpow := pow_le_pow_left₀ hrad hr q
  have hcpow := pow_le_pow_left₀ hc_nonneg hc q
  have hc2pow := pow_le_pow_left₀ hc2_nonneg hc2 q
  linarith

/-- Nonnegativity is retained separately because the Gaussian comparison
multiplies the bracket by an ordered factor. -/
theorem periodicSheet_closedGridGqBracket_nonneg (q : ℕ) (s : ℝ) :
    0 ≤ 1 +
      (closedGridDerivedUsableRadius periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff (pairToPlane (periodicSheetPoint s)))⁻¹ ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicSheetPoint s)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicSheetPoint s))) ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicSheetPoint s)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicSheetPoint s)) ^ 2) ^ q := by
  have hsigma : 0 ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicSheetPoint s)) :=
    (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹).trans
      (one_third_le_periodicSheet_gluedCramerScale_global s)
  have hK : 0 ≤ canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicSheetPoint s)) + 1 := by
    have hbase := one_le_canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicSheetPoint s))
    linarith
  have hrad : 0 ≤ (closedGridDerivedUsableRadius periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicSheetPoint s)))⁻¹ := by
    exact inv_nonneg.mpr (le_trans (by norm_num : (0 : ℝ) ≤ (108 : ℝ)⁻¹)
      (periodicSheet_closedGridUsableRadius_ge_inv_one_zero_eight s))
  exact add_nonneg
    (add_nonneg
      (add_nonneg zero_le_one (pow_nonneg hrad _))
      (pow_nonneg (div_nonneg hK hsigma) _))
    (pow_nonneg (div_nonneg hK (sq_nonneg _)) _)

/-- Exact real-valued Gaussian envelope for the project-defined live sheet
integrand.  The only remaining step toward N2 finiteness is to transport this
one-dimensional Gaussian through the sheet's Hausdorff parametrization. -/
theorem periodicSheet_closedGridIntrinsicGq_le_gaussianEnvelope (q : ℕ) (s : ℝ) :
    closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicSheetPoint s)) ≤
      (1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        Real.exp (-(s ^ 2) / 2) := by
  let hgrid := hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
    periodicNSRSSkeleton_contDiff
  let B : ℝ := 1 +
      (closedGridDerivedUsableRadius periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff (pairToPlane (periodicSheetPoint s)))⁻¹ ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton hgrid
        (pairToPlane (periodicSheetPoint s)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicSheetPoint s))) ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton hgrid
        (pairToPlane (periodicSheetPoint s)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicSheetPoint s)) ^ 2) ^ q
  let C : ℝ := 1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q
  have hB : B ≤ C := by
    simpa [B, C, hgrid] using periodicSheet_closedGridGqBracket_le q s
  have hBnonneg : 0 ≤ B := by
    simpa [B, hgrid] using periodicSheet_closedGridGqBracket_nonneg q s
  have hgauss := periodicSheet_gaussianWeight_le_realGaussian s
  have hgram := one_le_periodicNSRSSkeleton_normalGram_on_sheet s
  have hgram_pos : 0 < periodicNSRSSkeleton.normalGram
      (pairToPlane (periodicSheetPoint s)) := lt_of_lt_of_le (by norm_num) hgram
  have hgaussian_nonneg : 0 ≤ periodicNSRSSkeleton.gaussianWeight
      (pairToPlane (periodicSheetPoint s)) := by
    unfold NSRSFibreSkeleton.gaussianWeight
    positivity
  change periodicNSRSSkeleton.gaussianWeight (pairToPlane (periodicSheetPoint s)) /
      periodicNSRSSkeleton.normalGram (pairToPlane (periodicSheetPoint s)) * B ≤ _
  calc
    periodicNSRSSkeleton.gaussianWeight (pairToPlane (periodicSheetPoint s)) /
        periodicNSRSSkeleton.normalGram (pairToPlane (periodicSheetPoint s)) * B ≤
        periodicNSRSSkeleton.gaussianWeight (pairToPlane (periodicSheetPoint s)) * B := by
          exact mul_le_mul_of_nonneg_right
            (div_le_self hgaussian_nonneg hgram) hBnonneg
    _ ≤ Real.exp (-(s ^ 2) / 2) * B :=
      mul_le_mul_of_nonneg_right hgauss hBnonneg
    _ = Real.exp (-(s ^ 2) / 2) * B := rfl
    _ ≤ Real.exp (-(s ^ 2) / 2) * C :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = C * Real.exp (-(s ^ 2) / 2) := by ring

end

end VPSP.P2NSRSPeriodicSheetEnvelope

#print axioms VPSP.P2NSRSPeriodicSheetEnvelope.periodicSheet_gaussianWeight_le_realGaussian
#print axioms VPSP.P2NSRSPeriodicSheetEnvelope.periodicSheet_remainder_div_gluedCramerScale_le_fifty_four
#print axioms VPSP.P2NSRSPeriodicSheetEnvelope.periodicSheet_remainder_div_gluedCramerScale_sq_le_one_sixty_two
#print axioms VPSP.P2NSRSPeriodicSheetEnvelope.periodicSheet_closedGridUsableRadius_ge_inv_one_zero_eight
#print axioms VPSP.P2NSRSPeriodicSheetEnvelope.periodicSheet_closedGridIntrinsicGq_le_gaussianEnvelope

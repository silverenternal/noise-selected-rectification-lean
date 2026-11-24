import Research.NoiseSelectedRectification.N1AffineHorizontalGaussianTransport20260924
import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudget

/-!
# Affine literal closed-grid `G_q` budget

This atom evaluates every affine closed-grid factor that is already exact and
uses the registered lower bound for the *same* glued Cramer field.  It proves
a literal Gaussian envelope and the one-stratum global budget.  The Cramer
field is bounded below by `1/2`; this file does not claim its exact value.
-/

namespace VPSP.N1AffineClosedGridGqBudget20260924

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.N1AffineClosedGridTaylorExact20260924
open VPSP.N1AffineCramerNormalGram20260924
open VPSP.N1AffineHorizontalGaussianTransport20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

private abbrev affineHgrid := hasClosedIntegerTaylorCertificates_of_contDiff
  affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1

/-- The literal usable radius is uniformly bounded below using the exact
window/remainder and the live Cramer lower bound. -/
theorem one_eighth_le_affineSheet_closedGridDerivedUsableRadius (x : Plane) :
    ((8 : ℝ)⁻¹) ≤ closedGridDerivedUsableRadius affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 x := by
  unfold closedGridDerivedUsableRadius
  dsimp
  apply le_min
  · rw [affineSheet_canonicalClosedTaylorWindow_eq_one]
    norm_num
  · rw [affineSheet_canonicalClosedTaylorRemainder_eq_one]
    have hs0 := one_half_le_affineSheet_gluedCramerScale x
    have hs : (2 : ℝ)⁻¹ ≤ gluedPivotDerivativeCramerScale affineSheetNSRSSkeleton.forward x := by
      simpa [affineSheetNSRSSkeleton] using hs0
    have hdenom : 0 < (2 : ℝ) * (1 + 1) := by norm_num
    rw [le_div_iff₀ hdenom]
    nlinarith

/-- Reciprocal form needed by the displayed `G_q` bracket. -/
theorem affineSheet_closedGridDerivedUsableRadius_inv_le_eight (x : Plane) :
    (closedGridDerivedUsableRadius affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 x)⁻¹ ≤ 8 := by
  have hr := one_eighth_le_affineSheet_closedGridDerivedUsableRadius x
  have hrpos : 0 < closedGridDerivedUsableRadius affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 x :=
    lt_of_lt_of_le (by norm_num) hr
  rw [inv_le_iff_one_le_mul₀ hrpos]
  nlinarith

/-- First literal Taylor/Cramer ratio. -/
theorem affineSheet_remainder_div_gluedCramerScale_le_four (x : Plane) :
    (canonicalClosedTaylorRemainder affineSheetNSRSSkeleton affineHgrid x + 1) /
      gluedPivotDerivativeCramerScale affineSheetPlaneForward x ≤ 4 := by
  rw [affineSheet_canonicalClosedTaylorRemainder_eq_one]
  have hs := one_half_le_affineSheet_gluedCramerScale x
  have hspos : 0 < gluedPivotDerivativeCramerScale affineSheetPlaneForward x :=
    lt_of_lt_of_le (by norm_num) hs
  rw [div_le_iff₀ hspos]
  nlinarith

/-- Squared literal Taylor/Cramer ratio. -/
theorem affineSheet_remainder_div_gluedCramerScale_sq_le_eight (x : Plane) :
    (canonicalClosedTaylorRemainder affineSheetNSRSSkeleton affineHgrid x + 1) /
      gluedPivotDerivativeCramerScale affineSheetPlaneForward x ^ 2 ≤ 8 := by
  rw [affineSheet_canonicalClosedTaylorRemainder_eq_one]
  have hs := one_half_le_affineSheet_gluedCramerScale x
  have hspos : 0 < gluedPivotDerivativeCramerScale affineSheetPlaneForward x :=
    lt_of_lt_of_le (by norm_num) hs
  have hsq : (1 / 4 : ℝ) ≤ gluedPivotDerivativeCramerScale affineSheetPlaneForward x ^ 2 := by
    nlinarith [sq_nonneg (gluedPivotDerivativeCramerScale affineSheetPlaneForward x - (1 / 2 : ℝ))]
  rw [div_le_iff₀ (sq_pos_of_pos hspos)]
  nlinarith

/-- Uniform bound for the exact non-Gaussian bracket in the live affine
closed-grid integrand. -/
theorem affineSheet_closedGridGqBracket_le (q : ℕ) (x : Plane) :
    1 +
      (closedGridDerivedUsableRadius affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 x)⁻¹ ^ q +
      ((canonicalClosedTaylorRemainder affineSheetNSRSSkeleton affineHgrid x + 1) /
        gluedPivotDerivativeCramerScale affineSheetPlaneForward x) ^ q +
      ((canonicalClosedTaylorRemainder affineSheetNSRSSkeleton affineHgrid x + 1) /
        gluedPivotDerivativeCramerScale affineSheetPlaneForward x ^ 2) ^ q ≤
      1 + (8 : ℝ) ^ q + (4 : ℝ) ^ q + (8 : ℝ) ^ q := by
  have hr := affineSheet_closedGridDerivedUsableRadius_inv_le_eight x
  have hc := affineSheet_remainder_div_gluedCramerScale_le_four x
  have hc2 := affineSheet_remainder_div_gluedCramerScale_sq_le_eight x
  have hrnonneg : 0 ≤ (closedGridDerivedUsableRadius affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 x)⁻¹ := by
    exact inv_nonneg.mpr (le_of_lt (closedGridDerivedUsableRadius_pos _ _ _))
  have hcnonneg : 0 ≤ (canonicalClosedTaylorRemainder affineSheetNSRSSkeleton affineHgrid x + 1) /
      gluedPivotDerivativeCramerScale affineSheetPlaneForward x := by
    rw [affineSheet_canonicalClosedTaylorRemainder_eq_one]
    exact div_nonneg (by norm_num) (le_of_lt (gluedPivotDerivativeCramerScale_pos _ _))
  have hc2nonneg : 0 ≤ (canonicalClosedTaylorRemainder affineSheetNSRSSkeleton affineHgrid x + 1) /
      gluedPivotDerivativeCramerScale affineSheetPlaneForward x ^ 2 := by
    rw [affineSheet_canonicalClosedTaylorRemainder_eq_one]
    exact div_nonneg (by norm_num) (sq_nonneg _)
  have hrpow := pow_le_pow_left₀ hrnonneg hr q
  have hcpow := pow_le_pow_left₀ hcnonneg hc q
  have hc2pow := pow_le_pow_left₀ hc2nonneg hc2 q
  linarith

/-- Exact affine live `G_q` field has a scalar Gaussian envelope. -/
theorem affineSheet_closedGridIntrinsicGq_le_gaussianEnvelope (q : ℕ) (s : ℝ) :
    closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 (affineSheetHorizontalParam s) ≤
      (1 + (8 : ℝ) ^ q + (4 : ℝ) ^ q + (8 : ℝ) ^ q) * Real.exp (-(s ^ 2) / 2) := by
  let x := affineSheetHorizontalParam s
  let B : ℝ := 1 +
    (closedGridDerivedUsableRadius affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 x)⁻¹ ^ q +
    ((canonicalClosedTaylorRemainder affineSheetNSRSSkeleton affineHgrid x + 1) /
      gluedPivotDerivativeCramerScale affineSheetPlaneForward x) ^ q +
    ((canonicalClosedTaylorRemainder affineSheetNSRSSkeleton affineHgrid x + 1) /
      gluedPivotDerivativeCramerScale affineSheetPlaneForward x ^ 2) ^ q
  let C : ℝ := 1 + (8 : ℝ) ^ q + (4 : ℝ) ^ q + (8 : ℝ) ^ q
  have hB : B ≤ C := affineSheet_closedGridGqBracket_le q x
  have hgauss : affineSheetNSRSSkeleton.gaussianWeight x = Real.exp (-(s ^ 2) / 2) :=
    affineSheet_gaussianWeight_horizontalParam s
  have hgram : affineSheetNSRSSkeleton.normalGram x = 1 := affineSheetNSRSSkeleton_normalGram_eq_one x
  change affineSheetNSRSSkeleton.gaussianWeight x / affineSheetNSRSSkeleton.normalGram x * B ≤ C * _
  rw [hgram, div_one, hgauss]
  rw [mul_comm (Real.exp (-(s ^ 2) / 2)) B]
  exact mul_le_mul_of_nonneg_right hB (le_of_lt (Real.exp_pos _))

/-- The single affine stratum has finite literal `G_q` mass. -/
theorem affineSheet_closedGridIntrinsicGqStratumMass_ne_top (q : ℕ) :
    closedGridIntrinsicGqStratumMass q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 affineSheetStratumDim () ≠ ∞ := by
  let f : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal
    (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 x)
  let C : ℝ := 1 + (8 : ℝ) ^ q + (4 : ℝ) ^ q + (8 : ℝ) ^ q
  have hf : Measurable f :=
    (measurable_closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1).ennreal_ofReal
  have hpoint : ∀ s : ℝ, f (affineSheetHorizontalParam s) ≤
      ENNReal.ofReal (C * Real.exp (-(s ^ 2) / 2)) := by
    intro s
    apply ENNReal.ofReal_le_ofReal
    exact affineSheet_closedGridIntrinsicGq_le_gaussianEnvelope q s
  unfold closedGridIntrinsicGqStratumMass affineSheetStratumDim
  change (∫⁻ x in affineSheetPlaneStratum (), f x ∂ Measure.euclideanHausdorffMeasure 1) ≠ ∞
  rw [← affineSheetNSRSSkeleton_zeroFibre,
    ← map_euclideanHausdorffMeasure_affineSheetHorizontalParam,
    lintegral_map hf affineSheetHorizontalParam_isometry.continuous.measurable,
    euclideanHausdorffMeasure_one_real_eq_volume]
  have hle : (∫⁻ s : ℝ, f (affineSheetHorizontalParam s) ∂volume) ≤
      ∫⁻ s : ℝ, ENNReal.ofReal (C * Real.exp (-(s ^ 2) / 2)) ∂volume :=
    lintegral_mono hpoint
  have hC : 0 ≤ C := by positivity
  have hint : Integrable (fun s : ℝ => C * Real.exp (-(s ^ 2) / 2)) volume := by
    apply Integrable.const_mul
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
    convert h using 1
    ext s
    congr 1
    ring
  intro htop
  apply (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => mul_nonneg hC (Real.exp_pos _).le)).2
  simpa using hint
  apply top_unique
  rw [← htop]
  exact hle

/-- The affine calibration satisfies the project literal global closed-grid
intrinsic budget. -/
theorem affineSheet_hasClosedGridIntrinsicGqBudget (q : ℕ) :
    HasClosedGridIntrinsicGqBudget q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 affineSheetStratumDim := by
  unfold HasClosedGridIntrinsicGqBudget
  rw [tsum_eq_single () (fun b hb => False.elim (hb (Subsingleton.elim _ _)))]
  exact affineSheet_closedGridIntrinsicGqStratumMass_ne_top q

end
end VPSP.N1AffineClosedGridGqBudget20260924

#print axioms VPSP.N1AffineClosedGridGqBudget20260924.one_eighth_le_affineSheet_closedGridDerivedUsableRadius
#print axioms VPSP.N1AffineClosedGridGqBudget20260924.affineSheet_closedGridIntrinsicGq_le_gaussianEnvelope
#print axioms VPSP.N1AffineClosedGridGqBudget20260924.affineSheet_closedGridIntrinsicGqStratumMass_ne_top
#print axioms VPSP.N1AffineClosedGridGqBudget20260924.affineSheet_hasClosedGridIntrinsicGqBudget

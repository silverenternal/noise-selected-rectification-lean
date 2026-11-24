import Research.NoiseSelectedRectification.N1AffineClosedGridGqBudget20260924
import Research.NoiseSelectedRectification.N3AffineActualFullEvidenceLimit20260926

/-! The literal closed-grid `G_0` density in the affine NSR-S chart retains
four budget terms. Its coefficient therefore differs from the actual
Gaussian likelihood coefficient even in this constant-rank model. -/

namespace VPSP.N2AffineGqVsActualEvidenceCoefficient20260927

open MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.N1AffineCramerNormalGram20260924
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineClosedGridGqBudget20260924
open VPSP.N3AffineActualFullEvidenceLimit20260926

noncomputable section

/-- At `q = 0`, the four terms in the actual closed-grid budget bracket are
all one, independently of the Taylor radius and remainder. -/
theorem affine_closedGridGq_zero_eq_four_mul_gaussian (t : ℝ) :
    closedGridDerivedIntrinsicGqIntegrand 0 affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1
      (affineSheetHorizontalParam t) =
      4 * Real.exp (-(t ^ 2) / 2) := by
  simp only [closedGridDerivedIntrinsicGqIntegrand, pow_zero,
    affineSheetNSRSSkeleton_normalGram_eq_one,
    affineSheet_gaussianWeight_horizontalParam, div_one]
  ring

/-- Exact whole-fibre intrinsic coefficient at `q = 0`. Its factor four is
part of the literal closed-grid definition, not a Gaussian normalizer. -/
theorem affine_closedGridGq_zero_mass_eq_four_sqrt_two_pi :
    closedGridIntrinsicGqStratumMass 0 affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1
      affineSheetStratumDim () = ENNReal.ofReal (4 * Real.sqrt (2 * Real.pi)) := by
  let f : VPSP.G2_2AffineSheetSkeleton20260923.Plane → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand 0 affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 x)
  have hf : Measurable f :=
    (measurable_closedGridDerivedIntrinsicGqIntegrand 0 affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1).ennreal_ofReal
  unfold closedGridIntrinsicGqStratumMass affineSheetStratumDim
  change (∫⁻ x in affineSheetPlaneStratum (), f x ∂Measure.euclideanHausdorffMeasure 1) = _
  rw [← affineSheetNSRSSkeleton_zeroFibre,
    ← map_euclideanHausdorffMeasure_affineSheetHorizontalParam,
    lintegral_map hf affineSheetHorizontalParam_isometry.continuous.measurable,
    euclideanHausdorffMeasure_one_real_eq_volume]
  have hgauss : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) volume := by
    convert (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)) using 1
    funext t
    congr 1
    ring
  have hint : Integrable (fun t : ℝ => 4 * Real.exp (-(t ^ 2) / 2)) volume :=
    hgauss.const_mul 4
  have hnonneg : 0 ≤ᵐ[volume] (fun t : ℝ => 4 * Real.exp (-(t ^ 2) / 2)) :=
    Filter.Eventually.of_forall (fun t => mul_nonneg (by norm_num) (Real.exp_nonneg _))
  simp_rw [f, affine_closedGridGq_zero_eq_four_mul_gaussian]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  rw [integral_const_mul]
  have hformula : (∫ t : ℝ, Real.exp (-(t ^ 2) / 2)) =
      Real.sqrt (2 * Real.pi) := by
    convert integral_gaussian (1 / 2) using 1
    · congr 1
      funext t
      ring
    · congr 1
      ring
  rw [hformula]

/-- Thus the affine intrinsic coefficient is strictly larger than the
actual full-evidence coefficient `1` proved by the Gaussian DCT theorem. -/
theorem one_lt_affine_closedGridGq_zero_coefficient :
    (1 : ℝ) < 4 * Real.sqrt (2 * Real.pi) := by
  have hπ : 3 < Real.pi := Real.pi_gt_three
  have hnonneg : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := by
    rw [Real.sq_sqrt (by positivity)]
  nlinarith

/-- The sole affine stratum turns the preceding exact mass into the literal
global closed-grid budget coefficient. -/
theorem affine_closedGridGq_zero_global_toReal_eq_four_sqrt_two_pi :
    (∑' alpha : Unit, closedGridIntrinsicGqStratumMass 0 affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1
      affineSheetStratumDim alpha).toReal =
      4 * Real.sqrt (2 * Real.pi) := by
  rw [tsum_eq_single () (fun alpha h => False.elim (h (Subsingleton.elim _ _)))]
  rw [affine_closedGridGq_zero_mass_eq_four_sqrt_two_pi]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Concrete failure of the attempted mass-conservation producer: the
actual normalized full evidence cannot tend to the literal `G_0` total. -/
theorem not_tendsto_affine_actualFullEvidence_to_closedGridGq_zero_total :
    ¬ Tendsto (fun epsilon : ℝ =>
      (∫ z : NSRSAmbient 2,
        VPSP.P2NSRSCanonicalComplementSuppression.residualGaussianLikelihood
          affineSheetNSRSSkeleton epsilon z
          ∂VPSP.G2_2AffineSheetGaussianPrior20260923.affineSheetStandardGaussianPrior) /
        epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' alpha : Unit, closedGridIntrinsicGqStratumMass 0
        affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1
        affineSheetStratumDim alpha).toReal) := by
  intro h
  have heq : (1 : ℝ) =
      (∑' alpha : Unit, closedGridIntrinsicGqStratumMass 0 affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1
        affineSheetStratumDim alpha).toReal :=
    tendsto_nhds_unique tendsto_affine_actualFullEvidence_div_epsilon_eq_one h
  rw [affine_closedGridGq_zero_global_toReal_eq_four_sqrt_two_pi] at heq
  linarith [one_lt_affine_closedGridGq_zero_coefficient]

end
end VPSP.N2AffineGqVsActualEvidenceCoefficient20260927

#print axioms VPSP.N2AffineGqVsActualEvidenceCoefficient20260927.affine_closedGridGq_zero_eq_four_mul_gaussian
#print axioms VPSP.N2AffineGqVsActualEvidenceCoefficient20260927.affine_closedGridGq_zero_mass_eq_four_sqrt_two_pi
#print axioms VPSP.N2AffineGqVsActualEvidenceCoefficient20260927.one_lt_affine_closedGridGq_zero_coefficient
#print axioms VPSP.N2AffineGqVsActualEvidenceCoefficient20260927.affine_closedGridGq_zero_global_toReal_eq_four_sqrt_two_pi
#print axioms VPSP.N2AffineGqVsActualEvidenceCoefficient20260927.not_tendsto_affine_actualFullEvidence_to_closedGridGq_zero_total

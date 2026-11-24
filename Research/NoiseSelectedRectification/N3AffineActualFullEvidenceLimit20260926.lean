import Research.NoiseSelectedRectification.N2AffineGlobalPhysicalProductDensity20260926
import Research.NoiseSelectedRectification.P2NormalOnlyAffineRescaling

/-!
The full ambient evidence of the literal affine skeleton has an exact
small-noise coefficient. This is proved directly from the complete Gaussian
prior and the global physical normal×tangent product density, without a
selected-cell allocation or finite-head exchange.
-/

namespace VPSP.N3AffineActualFullEvidenceLimit20260926

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.N2AffineGlobalPhysicalProductDensity20260926
open VPSP.P2NormalOnlyAffineRescaling

noncomputable section

/-- Full evidence as the real set integral of the shared physical product
density on the entire normal×tangent plane. -/
theorem affine_fullEvidence_eq_commonLebesgueIntegral
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z : NSRSAmbient 2,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) =
      ∫ p : ℝ × ℝ, affineCommonRealDensity epsilon p
        ∂((volume : Measure ℝ).prod volume) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  let f := residualGaussianLikelihood affineSheetNSRSSkeleton epsilon
  have hleft : Integrable f affineSheetStandardGaussianPrior := by
    have h := VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood
      affineSheetStandardGaussianPrior
      (VPSP.P2NSRSPromotedComplementTail.measurable_residualEnergy
        affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
      (VPSP.P2NSRSPromotedComplementTail.residualEnergy_nonneg
        affineSheetNSRSSkeleton) hepsilon
    rw [← VPSP.P2NSRSPromotedComplementTail.residualGaussianLikelihood_eq_energyGapLikelihood]
      at h
    exact h
  have hright := integrable_affineCommonRealDensity epsilon
  have hleft0 : 0 ≤ᵐ[affineSheetStandardGaussianPrior] f :=
    Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hright0 : 0 ≤ᵐ[((volume : Measure ℝ).prod volume)]
      affineCommonRealDensity epsilon :=
    Filter.Eventually.of_forall (affineCommonRealDensity_nonneg epsilon)
  apply (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae hleft0) (integral_nonneg_of_ae hright0)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hleft hleft0,
    ofReal_integral_eq_lintegral_ofReal hright hright0]
  have hmap := map_affine_fullLikelihood_eq_commonLebesgueDensity epsilon
  have hm : (affineSheetStandardGaussianPrior.withDensity
        (fun z => ENNReal.ofReal (f z))) Set.univ =
      (((volume : Measure ℝ).prod volume).withDensity
        (fun p : ℝ × ℝ =>
          (gaussianPDF 0 1 p.1 * ENNReal.ofReal
            (Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2)))) *
            gaussianPDF 0 1 p.2)) Set.univ := by
    have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ Set.univ) hmap
    rwa [Measure.map_apply
      continuous_affineSheetGlobalProductCoordinate.measurable MeasurableSet.univ] at h
  rw [withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ] at hm
  simpa only [Measure.restrict_univ, f, ofReal_affineCommonRealDensity] using hm

def affineFullRescaledIntegrand (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (gaussianPDFReal 0 1 (epsilon * p.1) *
    Real.exp (-(p.1 ^ 2) / 2)) * gaussianPDFReal 0 1 p.2

def affineFullLimitIntegrand (p : ℝ × ℝ) : ℝ :=
  (gaussianPDFReal 0 1 0 *
    Real.exp (-(p.1 ^ 2) / 2)) * gaussianPDFReal 0 1 p.2

theorem affineCommonRealDensity_normalRescale
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    affineCommonRealDensity epsilon (normalAffine 0 epsilon p) =
      affineFullRescaledIntegrand epsilon p := by
  have hcancel : (epsilon * p.1) ^ 2 / (2 * epsilon ^ 2) = p.1 ^ 2 / 2 := by
    field_simp [hepsilon.ne']
  have hneg : -(epsilon * p.1) ^ 2 / (2 * epsilon ^ 2) =
      -(p.1 ^ 2) / 2 := by
    calc
      -(epsilon * p.1) ^ 2 / (2 * epsilon ^ 2) =
          -((epsilon * p.1) ^ 2 / (2 * epsilon ^ 2)) := by ring
      _ = -(p.1 ^ 2 / 2) := by rw [hcancel]
      _ = -(p.1 ^ 2) / 2 := by ring
  simp only [affineCommonRealDensity, affineFullRescaledIntegrand,
    normalAffine, zero_add, smul_eq_mul]
  rw [hneg]

theorem affine_fullEvidence_div_epsilon_eq_rescaledIntegral
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z : NSRSAmbient 2,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) / epsilon =
      ∫ p : ℝ × ℝ, affineFullRescaledIntegrand epsilon p
        ∂((volume : Measure ℝ).prod volume) := by
  rw [affine_fullEvidence_eq_commonLebesgueIntegral hepsilon]
  have h := integral_comp_normalAffine (volume : Measure ℝ) 0 hepsilon
    (affineCommonRealDensity epsilon)
  simp only [Module.finrank_self, pow_one] at h
  rw [← h]
  congr 1
  funext p
  exact affineCommonRealDensity_normalRescale hepsilon p

private theorem gaussianPDFReal_standard_le_at_zero (a : ℝ) :
    gaussianPDFReal 0 1 a ≤ gaussianPDFReal 0 1 0 := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one]
  have hexp : Real.exp (-a ^ 2 / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg a))
      (by positivity)
  simpa using mul_le_mul_of_nonneg_left hexp
    (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))

/-- Dominated convergence for the complete ambient evidence after one
normal rescaling. Unlike selected-cell DCT, there is no moving indicator. -/
theorem tendsto_integral_affineFullRescaledIntegrand :
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ,
      affineFullRescaledIntegrand epsilon p
        ∂((volume : Measure ℝ).prod volume))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, affineFullLimitIntegrand p
        ∂((volume : Measure ℝ).prod volume))) := by
  let B := affineFullLimitIntegrand
  have hgauss : Integrable (fun a : ℝ => Real.exp (-(a ^ 2) / 2)) volume := by
    convert (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)) using 1
    funext a
    congr 1
    ring
  have hB : Integrable B ((volume : Measure ℝ).prod volume) := by
    change Integrable (fun p : ℝ × ℝ =>
      (gaussianPDFReal 0 1 0 * Real.exp (-(p.1 ^ 2) / 2)) *
        gaussianPDFReal 0 1 p.2) _
    exact (hgauss.const_mul (gaussianPDFReal 0 1 0)).mul_prod
      (integrable_gaussianPDFReal 0 1)
  have hmeas : ∀ epsilon : ℝ,
      AEStronglyMeasurable (affineFullRescaledIntegrand epsilon)
        ((volume : Measure ℝ).prod volume) := by
    intro epsilon
    unfold affineFullRescaledIntegrand
    fun_prop
  have hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
        ‖affineFullRescaledIntegrand epsilon p‖ ≤ B p := by
    apply Eventually.of_forall
    intro epsilon
    apply ae_of_all
    intro p
    have hnormal : 0 ≤ gaussianPDFReal 0 1 (epsilon * p.1) :=
      gaussianPDFReal_nonneg 0 1 _
    have htangent : 0 ≤ gaussianPDFReal 0 1 p.2 :=
      gaussianPDFReal_nonneg 0 1 _
    have hg : 0 ≤ Real.exp (-(p.1 ^ 2) / 2) := Real.exp_nonneg _
    change ‖(gaussianPDFReal 0 1 (epsilon * p.1) *
      Real.exp (-(p.1 ^ 2) / 2)) * gaussianPDFReal 0 1 p.2‖ ≤ B p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hnormal hg) htangent)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gaussianPDFReal_standard_le_at_zero _) hg)
      htangent
  have hlim : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      Tendsto (fun epsilon : ℝ => affineFullRescaledIntegrand epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (B p)) := by
    apply ae_of_all
    intro p
    have hpdfCont : Continuous (gaussianPDFReal 0 1) := by
      unfold gaussianPDFReal
      fun_prop
    have hid : Tendsto (fun epsilon : ℝ => epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hpdf : Tendsto (fun epsilon : ℝ => gaussianPDFReal 0 1 (epsilon * p.1))
        (𝓝[>] (0 : ℝ)) (𝓝 (gaussianPDFReal 0 1 0)) := by
      apply hpdfCont.continuousAt.tendsto.comp
      simpa using hid.mul_const p.1
    simpa only [affineFullRescaledIntegrand, B, affineFullLimitIntegrand] using
      (hpdf.mul tendsto_const_nhds).mul tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall hmeas) hdom hB hlim

/-- The exact full-evidence limit coefficient is one for the registered
standard Gaussian prior. This normalization follows from the same Gaussian
PDF, not from any selected-cell charge or alternate allocation. -/
theorem integral_affineFullLimitIntegrand_eq_one :
    (∫ p : ℝ × ℝ, affineFullLimitIntegrand p
      ∂((volume : Measure ℝ).prod volume)) = 1 := by
  have hfactor : (∫ p : ℝ × ℝ, affineFullLimitIntegrand p
      ∂((volume : Measure ℝ).prod volume)) =
      (gaussianPDFReal 0 1 0 *
        ∫ a : ℝ, Real.exp (-(a ^ 2) / 2)) *
        (∫ t : ℝ, gaussianPDFReal 0 1 t) := by
    change (∫ p : ℝ × ℝ,
      (gaussianPDFReal 0 1 0 * Real.exp (-(p.1 ^ 2) / 2)) *
        gaussianPDFReal 0 1 p.2 ∂((volume : Measure ℝ).prod volume)) = _
    exact integral_prod_mul
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun a : ℝ => gaussianPDFReal 0 1 0 * Real.exp (-(a ^ 2) / 2))
      (gaussianPDFReal 0 1) |>.trans (by rw [integral_const_mul])
  rw [hfactor, integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) (by norm_num),
    mul_one]
  have hpdf (a : ℝ) : gaussianPDFReal 0 1 a =
      gaussianPDFReal 0 1 0 * Real.exp (-(a ^ 2) / 2) := by
    unfold gaussianPDFReal
    norm_num
  have hnorm : (∫ a : ℝ, gaussianPDFReal 0 1 a) =
      gaussianPDFReal 0 1 0 *
        (∫ a : ℝ, Real.exp (-(a ^ 2) / 2)) := by
    calc
      (∫ a : ℝ, gaussianPDFReal 0 1 a) =
          ∫ a : ℝ, gaussianPDFReal 0 1 0 * Real.exp (-(a ^ 2) / 2) := by
        apply integral_congr_ae
        filter_upwards with a
        exact hpdf a
      _ = _ := integral_const_mul _ _
  rw [← hnorm]
  exact integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) (by norm_num)

/-- Full real ambient evidence divided by noise converges to the strictly
positive exact coefficient `1`. -/
theorem tendsto_affine_actualFullEvidence_div_epsilon_eq_one :
    Tendsto (fun epsilon : ℝ =>
      (∫ z : NSRSAmbient 2,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z : NSRSAmbient 2,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon =
      ∫ p : ℝ × ℝ, affineFullRescaledIntegrand epsilon p
        ∂((volume : Measure ℝ).prod volume) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact affine_fullEvidence_div_epsilon_eq_rescaledIntegral hepsilon
  have hlim := tendsto_integral_affineFullRescaledIntegrand
  rw [integral_affineFullLimitIntegrand_eq_one] at hlim
  apply hlim.congr'
  filter_upwards [heq] with epsilon hε
  exact hε.symm

end
end VPSP.N3AffineActualFullEvidenceLimit20260926

#print axioms VPSP.N3AffineActualFullEvidenceLimit20260926.affine_fullEvidence_eq_commonLebesgueIntegral
#print axioms VPSP.N3AffineActualFullEvidenceLimit20260926.integral_affineFullLimitIntegrand_eq_one
#print axioms VPSP.N3AffineActualFullEvidenceLimit20260926.tendsto_affine_actualFullEvidence_div_epsilon_eq_one

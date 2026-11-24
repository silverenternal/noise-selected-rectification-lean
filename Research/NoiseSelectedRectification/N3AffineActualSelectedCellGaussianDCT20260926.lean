import Research.NoiseSelectedRectification.N3AffineActualSelectedCellIndicatorAE20260926
import Research.NoiseSelectedRectification.P2NormalOnlyAffineRescaling
import Research.NoiseSelectedRectification.P2NSRSNormalGaussianIntegrability

/-! Exact small-noise normal rescaling for the true affine selected-cell
global-coordinate trace.  The moving indicator is handled by the proved
finite zero-normal frontier; the density is the same shared physical product
density appearing in the literal affine likelihood COV. -/

namespace VPSP.N3AffineActualSelectedCellGaussianDCT20260926

open Set Filter Topology MeasureTheory ProbabilityTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926
open VPSP.N2AffineGlobalPhysicalProductDensity20260926
open VPSP.N3AffineActualSelectedCellIndicatorAE20260926
open VPSP.N3FixedCellIndicatorStability20260926
open VPSP.N1AffineSourceSphereFinite20260926
open VPSP.P2NSRSNormalGaussianIntegrability
open VPSP.P2NormalOnlyAffineRescaling

noncomputable section

private def movingCellIntegrand (C : Set (ℝ × ℝ)) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (normalAffine 0 epsilon ⁻¹' C).indicator
    (fun q => (gaussianPDFReal 0 1 (epsilon * q.1) *
      Real.exp (-(q.1 ^ 2) / 2)) * gaussianPDFReal 0 1 q.2) p

private def zeroTraceIntegrand (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  by classical exact if (0, p.2) ∈ C then
    (gaussianPDFReal 0 1 0 * Real.exp (-(p.1 ^ 2) / 2)) *
      gaussianPDFReal 0 1 p.2
  else 0

private theorem gaussianPDFReal_le_at_zero (a : ℝ) :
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

/-- Dominated convergence on one *actual* selected global-coordinate cell.
No rectangle, cylinder, or chart-selected proxy replaces its moving trace. -/
theorem tendsto_integral_moving_affine_actualSelectedCell
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    let C := affineSelectedGlobalCell hnonescape hne n
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ,
      movingCellIntegrand C epsilon p ∂((volume : Measure ℝ).prod volume))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, zeroTraceIntegrand C p
        ∂((volume : Measure ℝ).prod volume))) := by
  let C := affineSelectedGlobalCell hnonescape hne n
  let F := movingCellIntegrand C
  let L := zeroTraceIntegrand C
  let B : ℝ × ℝ → ℝ := fun p =>
    (gaussianPDFReal 0 1 0 * Real.exp (-(p.1 ^ 2) / 2)) *
      gaussianPDFReal 0 1 p.2
  have hC : MeasurableSet C := measurableSet_affineSelectedGlobalCell hnonescape hne n
  have hpdfCont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hB : Integrable B ((volume : Measure ℝ).prod volume) := by
    have hg : Integrable (fun a : ℝ => Real.exp (-(a ^ 2) / 2)) volume := by
      convert integrable_realGaussian_norm (V := ℝ)
        (show 0 < (1 / 2 : ℝ) by norm_num) using 1
      funext a
      congr 1
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    exact (hg.const_mul (gaussianPDFReal 0 1 0)).mul_prod
      (integrable_gaussianPDFReal 0 1)
  have hmeas : ∀ epsilon : ℝ,
      AEStronglyMeasurable (F epsilon) ((volume : Measure ℝ).prod volume) := by
    intro epsilon
    have hq : Continuous (normalAffine (0 : ℝ) epsilon : ℝ × ℝ → ℝ × ℝ) := by
      change Continuous (fun p : ℝ × ℝ => ((0 : ℝ) + epsilon • p.1, p.2))
      fun_prop
    have hW : Continuous (fun p : ℝ × ℝ =>
        (gaussianPDFReal 0 1 (epsilon * p.1) * Real.exp (-(p.1 ^ 2) / 2)) *
          gaussianPDFReal 0 1 p.2) := by fun_prop
    exact (hW.aestronglyMeasurable.indicator (hC.preimage hq.measurable))
  have hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
        ‖F epsilon p‖ ≤ B p := by
    apply Eventually.of_forall
    intro epsilon
    apply ae_of_all
    intro p
    by_cases hp : normalAffine 0 epsilon p ∈ C
    · have hnormal : 0 ≤ gaussianPDFReal 0 1 (epsilon * p.1) :=
        gaussianPDFReal_nonneg 0 1 _
      have htangent : 0 ≤ gaussianPDFReal 0 1 p.2 :=
        gaussianPDFReal_nonneg 0 1 _
      have hgauss : 0 ≤ Real.exp (-(p.1 ^ 2) / 2) := Real.exp_nonneg _
      have hp' : p ∈ normalAffine 0 epsilon ⁻¹' C := hp
      simp only [F, movingCellIntegrand, indicator_of_mem hp']
      change ‖(gaussianPDFReal 0 1 (epsilon * p.1) *
        Real.exp (-(p.1 ^ 2) / 2)) * gaussianPDFReal 0 1 p.2‖ ≤ B p
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hnormal hgauss) htangent)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (gaussianPDFReal_le_at_zero _ ) hgauss)
        htangent
    · change ‖(normalAffine 0 epsilon ⁻¹' C).indicator
        (fun q => (gaussianPDFReal 0 1 (epsilon * q.1) *
          Real.exp (-(q.1 ^ 2) / 2)) * gaussianPDFReal 0 1 q.2) p‖ ≤ B p
      have hp' : p ∉ normalAffine 0 epsilon ⁻¹' C := hp
      rw [indicator_of_notMem hp', norm_zero]
      exact mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 0)
        (Real.exp_nonneg _)) (gaussianPDFReal_nonneg 0 1 p.2)
  have hzero : (volume : Measure ℝ) {t : ℝ | (0, t) ∈ frontier C} = 0 := by
    change (volume : Measure ℝ) {t : ℝ | (0, t) ∈
      frontier (affineSelectedGlobalCell hnonescape hne n)} = 0
    rw [affineSelectedGlobalCell_eq_linearImage]
    exact volume_affine_actual_selectedCell_globalProduct_frontier_zeroTrace_eq_zero
      hnonescape hne n
  have hgood : ∀ᵐ t : ℝ ∂volume, (0, t) ∉ frontier C := by
    rw [ae_iff]
    simpa only [Set.compl_setOf, not_not] using hzero
  have hgoodProd : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      (0, p.2) ∉ frontier C := by
    have hm : MeasurableSet {p : ℝ × ℝ | (0, p.2) ∉ frontier C} := by
      have hc : Continuous (fun p : ℝ × ℝ => ((0 : ℝ), p.2)) := by fun_prop
      exact isClosed_frontier.isOpen_compl.measurableSet.preimage hc.measurable
    apply (Measure.ae_prod_iff_ae_ae hm).2
    exact Filter.Eventually.of_forall (fun u => hgood)
  have hlim : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      Tendsto (fun epsilon : ℝ => F epsilon p) (𝓝[>] (0 : ℝ)) (𝓝 (L p)) := by
    filter_upwards [hgoodProd] with p hp
    have hstable := eventually_normalRay_mem_iff_zero_mem C 0 p.2 p.1 hp
    have hpdf : Tendsto (fun epsilon : ℝ => gaussianPDFReal 0 1 (epsilon * p.1))
        (𝓝[>] (0 : ℝ)) (𝓝 (gaussianPDFReal 0 1 0)) := by
      apply hpdfCont.continuousAt.tendsto.comp
      have hid : Tendsto (fun epsilon : ℝ => epsilon)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul_const p.1
    have hW : Tendsto (fun epsilon : ℝ =>
        (gaussianPDFReal 0 1 (epsilon * p.1) * Real.exp (-(p.1 ^ 2) / 2)) *
          gaussianPDFReal 0 1 p.2) (𝓝[>] (0 : ℝ)) (𝓝 (B p)) :=
      (hpdf.mul tendsto_const_nhds).mul tendsto_const_nhds
    by_cases h0 : (0, p.2) ∈ C
    · have hevent : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          normalAffine 0 epsilon p ∈ C := by
        filter_upwards [hstable] with epsilon he
        simpa only [normalAffine, zero_add, smul_eq_mul] using he.mpr h0
      have hh : Tendsto (fun epsilon : ℝ => F epsilon p)
          (𝓝[>] (0 : ℝ)) (𝓝 (B p)) := by
        apply hW.congr'
        filter_upwards [hevent] with epsilon he
        have hp' : p ∈ normalAffine 0 epsilon ⁻¹' C := he
        simp only [F, movingCellIntegrand, indicator_of_mem hp']
      simpa only [L, zeroTraceIntegrand, if_pos h0] using hh
    · have hevent : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          normalAffine 0 epsilon p ∉ C := by
        filter_upwards [hstable] with epsilon he
        intro hmem
        exact h0 (he.mp (by simpa only [normalAffine, zero_add, smul_eq_mul] using hmem))
      have hh : Tendsto (fun epsilon : ℝ => F epsilon p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [hevent] with epsilon he
        have hp' : p ∉ normalAffine 0 epsilon ⁻¹' C := he
        simp only [F, movingCellIntegrand, indicator_of_notMem hp']
      simpa only [L, zeroTraceIntegrand, if_neg h0] using hh
  have hDCT := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall hmeas) hdom hB hlim
  simpa only [F, L] using hDCT

private theorem affineCommonRealDensity_rescaled_eq
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    affineCommonRealDensity epsilon (normalAffine 0 epsilon p) =
      (gaussianPDFReal 0 1 (epsilon * p.1) * Real.exp (-(p.1 ^ 2) / 2)) *
        gaussianPDFReal 0 1 p.2 := by
  have hcancel : (epsilon * p.1) ^ 2 / (2 * epsilon ^ 2) = p.1 ^ 2 / 2 := by
    field_simp [hepsilon.ne']
  have hneg : -(epsilon * p.1) ^ 2 / (2 * epsilon ^ 2) = -(p.1 ^ 2) / 2 := by
    calc
      -(epsilon * p.1) ^ 2 / (2 * epsilon ^ 2) =
          -((epsilon * p.1) ^ 2 / (2 * epsilon ^ 2)) := by ring
      _ = -(p.1 ^ 2 / 2) := by rw [hcancel]
      _ = -(p.1 ^ 2) / 2 := by ring
  simp only [affineCommonRealDensity, normalAffine, zero_add, smul_eq_mul]
  rw [hneg]

/-- Exact `epsilon⁻¹` likelihood limit of every *literal* promoted affine
selected cell.  The coefficient is the Gaussian normal integral against the
zero-normal section of that same physical global-coordinate cell. -/
theorem tendsto_affine_actualSelectedCell_likelihood_div_epsilon
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    let C := affineSelectedGlobalCell hnonescape hne n
    Tendsto (fun epsilon : ℝ =>
      (∫ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂VPSP.G2_2AffineSheetGaussianPrior20260923.affineSheetStandardGaussianPrior) /
        epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, zeroTraceIntegrand C p
        ∂((volume : Measure ℝ).prod volume))) := by
  let C := affineSelectedGlobalCell hnonescape hne n
  have hDCT := tendsto_integral_moving_affine_actualSelectedCell hnonescape hne n
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂VPSP.G2_2AffineSheetGaussianPrior20260923.affineSheetStandardGaussianPrior) /
          epsilon =
      ∫ p : ℝ × ℝ, movingCellIntegrand C epsilon p
        ∂((volume : Measure ℝ).prod volume) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hphysical := integral_affine_actualSelectedCell_eq_commonLebesgueProduct
      hnonescape hne n hepsilon
    have hC : MeasurableSet C := measurableSet_affineSelectedGlobalCell hnonescape hne n
    have hscale := setIntegral_div_noise_pow_eq_indicator
      (volume : Measure ℝ) (0 : ℝ) hepsilon C hC
        (affineCommonRealDensity epsilon)
    rw [affineActualSelectedCellTrace_eq_globalCell] at hphysical
    rw [hphysical]
    simpa only [Module.finrank_self, pow_one, C, movingCellIntegrand,
      affineCommonRealDensity_rescaled_eq hepsilon] using hscale
  exact hDCT.congr' (heq.mono fun epsilon h => h.symm)

/-- The exact limit coefficient factors into the universal normal Gaussian
integral and the literal zero-normal tangent Gaussian charge of the *same*
selected global-coordinate cell. -/
theorem zeroTraceIntegral_eq_normalGaussian_mul_tangentCharge
    (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
    (∫ p : ℝ × ℝ, zeroTraceIntegrand C p
      ∂((volume : Measure ℝ).prod volume)) =
      (gaussianPDFReal 0 1 0 *
        ∫ u : ℝ, Real.exp (-(u ^ 2) / 2)) *
        (∫ t in {t : ℝ | (0, t) ∈ C}, gaussianPDFReal 0 1 t) := by
  let B : Set ℝ := {t | (0, t) ∈ C}
  have hB : MeasurableSet B := by
    have hmap : Measurable (fun t : ℝ => ((0 : ℝ), t)) := by fun_prop
    exact hC.preimage hmap
  have hfun : zeroTraceIntegrand C =
      (Set.univ ×ˢ B).indicator (fun p : ℝ × ℝ =>
        (gaussianPDFReal 0 1 0 * Real.exp (-(p.1 ^ 2) / 2)) *
          gaussianPDFReal 0 1 p.2) := by
    funext p
    by_cases hp : p.2 ∈ B
    · have hpc : (0, p.2) ∈ C := hp
      simp only [zeroTraceIntegrand, if_pos hpc, indicator_of_mem
        (show p ∈ Set.univ ×ˢ B from ⟨mem_univ _, hp⟩)]
    · have hpc : (0, p.2) ∉ C := hp
      simp only [zeroTraceIntegrand, if_neg hpc, indicator_of_notMem
        (show p ∉ Set.univ ×ˢ B from fun h => hp h.2)]
  rw [hfun, integral_indicator (MeasurableSet.univ.prod hB)]
  have hproduct := setIntegral_prod_mul
    (fun u : ℝ => gaussianPDFReal 0 1 0 * Real.exp (-(u ^ 2) / 2))
    (gaussianPDFReal 0 1) Set.univ B
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  simpa only [setIntegral_univ, integral_const_mul] using hproduct

/-- Final same-cell affine coefficient formula: the literal selected-cell
likelihood has a rank-one noise limit given by its exact zero-normal
Gaussian tangent charge. -/
theorem tendsto_affine_actualSelectedCell_likelihood_div_epsilon_eq_tangentCharge
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    let C := affineSelectedGlobalCell hnonescape hne n
    Tendsto (fun epsilon : ℝ =>
      (∫ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂VPSP.G2_2AffineSheetGaussianPrior20260923.affineSheetStandardGaussianPrior) /
        epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((gaussianPDFReal 0 1 0 *
        ∫ u : ℝ, Real.exp (-(u ^ 2) / 2)) *
        (∫ t in {t : ℝ | (0, t) ∈ C}, gaussianPDFReal 0 1 t))) := by
  let C := affineSelectedGlobalCell hnonescape hne n
  have hC : MeasurableSet C := measurableSet_affineSelectedGlobalCell hnonescape hne n
  have hlim := tendsto_affine_actualSelectedCell_likelihood_div_epsilon
    hnonescape hne n
  dsimp only at hlim ⊢
  rw [zeroTraceIntegral_eq_normalGaussian_mul_tangentCharge C hC] at hlim
  exact hlim

end
end VPSP.N3AffineActualSelectedCellGaussianDCT20260926

#print axioms VPSP.N3AffineActualSelectedCellGaussianDCT20260926.tendsto_integral_moving_affine_actualSelectedCell
#print axioms VPSP.N3AffineActualSelectedCellGaussianDCT20260926.tendsto_affine_actualSelectedCell_likelihood_div_epsilon
#print axioms VPSP.N3AffineActualSelectedCellGaussianDCT20260926.zeroTraceIntegral_eq_normalGaussian_mul_tangentCharge
#print axioms VPSP.N3AffineActualSelectedCellGaussianDCT20260926.tendsto_affine_actualSelectedCell_likelihood_div_epsilon_eq_tangentCharge

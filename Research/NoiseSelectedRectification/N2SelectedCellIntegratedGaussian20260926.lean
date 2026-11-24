import Research.NoiseSelectedRectification.N2SelectedCellProjectedGaussian20260926

/-! A finite, genuine whole-cell Gaussian mass bound on the actual selected
coordinate image. The bound retains its cell-dependent determinant floor. -/

namespace VPSP.N2SelectedCellIntegratedGaussian20260926

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.N2SelectedCellProjectedGaussian20260926
open VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926

noncomputable section

def selectedCellProjectedGaussian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (epsilon : ℝ) (w : NSRSAmbient d) : ℝ :=
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  Real.exp (-‖(e w).fst - derivativeRangeProjection
    (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2))

def selectedCellCOVDensity
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (epsilon : ℝ) (w : NSRSAmbient d) : ℝ :=
  selectedCellInverseJacobian data hclean howner hnonescape hne n w *
    ((prior.normalizingConstant * data.gaussianWeight
      (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)) *
      residualGaussianLikelihood data epsilon
        (selectedCellPhysicalInverse data hclean howner hnonescape hne n w))

theorem continuous_selectedCellProjectedGaussian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) (epsilon : ℝ) :
    Continuous (selectedCellProjectedGaussian data hclean howner hnonescape hne n epsilon) := by
  unfold selectedCellProjectedGaussian
  fun_prop

theorem selectedCellCOVDensity_continuousOn
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (epsilon : ℝ) :
    ContinuousOn (selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon)
      (selectedCellChartImage data hclean howner hnonescape hne n) := by
  let S := selectedCellChartImage data hclean howner hnonescape hne n
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let ambient := nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n
  let D := localCOVCellDerivative data hclean x ambient
  have hψ : ContinuousOn ψ S := by
    intro w hw
    exact (selectedCellPhysicalInverse_contDiffAt data hclean howner hnonescape hne n w hw).continuousAt.continuousWithinAt
  have hD : Continuous (fun z => |(D z).det|) := by
    exact (ContinuousLinearMap.continuous_det.comp
      ((contDiff_ambientizedRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x ambient).continuous_fderiv one_ne_zero)).abs
  have hJ : ContinuousOn (fun w => (|(D (ψ w)).det|)⁻¹) S := by
    exact (hD.comp_continuousOn hψ).inv₀ (by
      intro w hw
      have hbound := selectedCellInverseJacobian_le_floor_inv
        data hclean howner hnonescape hne n w hw
      have hfloor := selectedCellDeterminantFloor_pos
        data hclean howner hnonescape hne n
      have hcert : selectedCellDeterminantFloor data hclean howner hnonescape hne n ≤
          |(D (ψ w)).det| := by
        exact selectedCellDeterminantFloor_le_forwardJacobian
          data hclean howner hnonescape hne n w hw
      exact ne_of_gt (lt_of_lt_of_le hfloor hcert))
  change ContinuousOn
    (fun w => (|(D (ψ w)).det|)⁻¹ *
      ((prior.normalizingConstant * data.gaussianWeight (ψ w)) *
        residualGaussianLikelihood data epsilon (ψ w))) S
  exact hJ.mul (((prior.continuous_gaussianDensity.comp_continuousOn hψ).mul
    ((continuous_residualGaussianLikelihood data hclean epsilon).comp_continuousOn hψ)))

/-- An actual finite-noise physical mass estimate on the whole disjointified
cell. The coefficient is derived from that cell's canonical certificate;
summability over all cells is not asserted. -/
theorem selectedCell_likelihood_le_projectedGaussianIntegral
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      residualGaussianLikelihood data epsilon z ∂mu) ≤
      ((selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
        prior.normalizingConstant) *
      ∫ w in selectedCellChartImage data hclean howner hnonescape hne n,
        selectedCellProjectedGaussian data hclean howner hnonescape hne n epsilon w := by
  let S := selectedCellChartImage data hclean howner hnonescape hne n
  let G := selectedCellProjectedGaussian data hclean howner hnonescape hne n epsilon
  let F := selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon
  let C := (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
    prior.normalizingConstant
  have hS : MeasurableSet S :=
    measurableSet_nearLevelCanonicalAllocatedCell_chart_image
      data hclean howner hnonescape hne n
  have hSbounded : Bornology.IsBounded S :=
    isBounded_selectedCellChartImage data hclean howner hnonescape hne n
  have hSfinite : volume S < ∞ := hSbounded.measure_lt_top
  have hclosure : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hSbounded.closure
  have hGcont : Continuous G :=
    continuous_selectedCellProjectedGaussian data hclean howner hnonescape hne n epsilon
  have hRint : IntegrableOn (fun w => C * G w) S volume := by
    have hcont : Continuous (fun w => C * G w) := continuous_const.mul hGcont
    exact (hcont.continuousOn.integrableOn_compact hclosure).mono_set subset_closure
  have hFcont : ContinuousOn F S :=
    selectedCellCOVDensity_continuousOn data hclean howner hnonescape hne n prior epsilon
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr
      (selectedCellDeterminantFloor_pos data hclean howner hnonescape hne n).le)
      prior.normalizingConstant_pos.le
  have hFnonneg : ∀ w ∈ S, 0 ≤ F w := by
    intro w hw
    have hJ : 0 ≤ selectedCellInverseJacobian data hclean howner hnonescape hne n w := by
      unfold selectedCellInverseJacobian
      positivity
    have hW : 0 ≤ data.gaussianWeight
        (selectedCellPhysicalInverse data hclean howner hnonescape hne n w) := Real.exp_nonneg _
    have hL : 0 ≤ residualGaussianLikelihood data epsilon
        (selectedCellPhysicalInverse data hclean howner hnonescape hne n w) := Real.exp_nonneg _
    exact mul_nonneg hJ (mul_nonneg
      (mul_nonneg prior.normalizingConstant_pos.le hW) hL)
  have hpoint : ∀ w ∈ S, F w ≤ C * G w := by
    intro w hw
    have h := selectedCell_inverseCOV_integrand_le_projectedGaussian
      data hclean howner hnonescape hne n prior w hw hepsilon
    simpa only [F, C, G, selectedCellCOVDensity, selectedCellProjectedGaussian,
      mul_assoc] using h
  have hFint : IntegrableOn F S volume := by
    apply IntegrableOn.of_bound hSfinite (hFcont.aestronglyMeasurable hS) C
    filter_upwards [ae_restrict_mem hS] with w hw
    have hGle : G w ≤ 1 := by
      unfold G selectedCellProjectedGaussian
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hFC : F w ≤ C := (hpoint w hw).trans
      (by simpa using mul_le_mul_of_nonneg_left hGle hC)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hFnonneg w hw)] using hFC
  have hm := setIntegral_mono_on hFint hRint hS hpoint
  rw [integral_const_mul] at hm
  rw [selectedCell_gaussianLikelihood_inverseCOV
    data hclean howner hnonescape hne n prior epsilon]
  simpa only [F, C, G, S, selectedCellCOVDensity] using hm

end
end VPSP.N2SelectedCellIntegratedGaussian20260926

#print axioms VPSP.N2SelectedCellIntegratedGaussian20260926.selectedCell_likelihood_le_projectedGaussianIntegral

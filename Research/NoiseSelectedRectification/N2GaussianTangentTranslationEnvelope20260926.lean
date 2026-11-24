import Research.NoiseSelectedRectification.N2SelectedCellOffFibreWeightedMajorant20260926

/-! A physical Gaussian prior retains tangent decay in every translated
orthogonal normal/tangent frame, with an explicit centre cost. -/

namespace VPSP.N2GaussianTangentTranslationEnvelope20260926

open MeasureTheory
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellProjectedGaussian20260926
open VPSP.N2SelectedCellIntegratedGaussian20260926
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2SelectedCellOffFibreWeightedMajorant20260926
open VPSP.P2LinearProductRescaling
open VPSP.P2NSRSNormalGaussianIntegrability

noncomputable section

/-- A translated orthogonal projection has Gaussian decay at rate one half
of the original squared-norm rate, up to the explicit centre cost. -/
theorem gaussianWeight_le_translated_projection_gaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K : Submodule ℝ E) (x z : E) :
    Real.exp (-‖z‖ ^ 2 / 2) ≤
      Real.exp (‖x‖ ^ 2 / 2) *
        Real.exp (-‖K.orthogonalProjectionOnto (z - x)‖ ^ 2 / 4) := by
  have hproj : ‖K.orthogonalProjectionOnto (z - x)‖ ≤ ‖z - x‖ :=
    K.norm_orthogonalProjectionOnto_apply_le (z - x)
  have htri : ‖z - x‖ ≤ ‖z‖ + ‖x‖ := norm_sub_le z x
  have ht : ‖K.orthogonalProjectionOnto (z - x)‖ ≤ ‖z‖ + ‖x‖ :=
    hproj.trans htri
  have hsq : ‖K.orthogonalProjectionOnto (z - x)‖ ^ 2 ≤
      (‖z‖ + ‖x‖) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht
  have htwice : (‖z‖ + ‖x‖) ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z‖ - ‖x‖)]
  have hrate : -‖z‖ ^ 2 / 2 ≤
      ‖x‖ ^ 2 / 2 - ‖K.orthogonalProjectionOnto (z - x)‖ ^ 2 / 4 := by
    nlinarith
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Applied to the literal F-side Gaussian weight and the derivative-defined
tangent projection. No chart source or local inverse is assumed. -/
theorem gaussianWeight_le_Fside_tangent_gaussian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x z : NSRSAmbient d) :
    data.gaussianWeight z ≤
      Real.exp (‖x‖ ^ 2 / 2) *
        Real.exp (-‖orthogonalKernelCoordinate
          (fderiv ℝ (derivativeRangeResidual data.forward x) x) (z - x)‖ ^ 2 / 4) := by
  simpa only [NSRSFibreSkeleton.gaussianWeight, orthogonalKernelCoordinate] using
    gaussianWeight_le_translated_projection_gaussian
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker x z

/-- On every point of the *actual selected curved chart image*, the physical
Gaussian prior has a noise-independent tangent Gaussian envelope. The
coordinate is the same selected chart coordinate used by the finite-noise
inverse COV, not a replacement local inverse. -/
theorem selectedCell_gaussianWeight_le_tangentGaussian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    data.gaussianWeight
      (selectedCellPhysicalInverse data hclean howner hnonescape hne n w) ≤
      Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-‖(e w).snd‖ ^ 2 / 4) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  have htarget : e w ∈ chart.target :=
    selectedCell_euclideanCoordinate_mem_chart_target data hclean howner hnonescape hne n w hw
  have hsnd := congrArg (fun p => p.snd) (chart.right_inv htarget)
  have hψ : ψ w = chart.symm (e w) := by
    have he : e w = WithLp.toLp 2
        ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm w) := rfl
    rw [he]
    exact selectedCellPhysicalInverse_eq_euclideanChart_symm
      data hclean howner hnonescape hne n w
  have htangent : orthogonalKernelCoordinate
      (fderiv ℝ (derivativeRangeResidual data.forward x) x) (ψ w - x) =
      (e w).snd := by
    change orthogonalKernelCoordinate
      (fderiv ℝ (derivativeRangeResidual data.forward x) x) (chart.symm (e w) - x) =
      (e w).snd at hsnd
    rw [hψ]
    exact hsnd
  have hprior := gaussianWeight_le_Fside_tangent_gaussian data x (ψ w)
  simpa only [htangent] using hprior

/-- On the entire literal selected curved image, the full inverse-COV
density has separable normal and tangent Gaussian decay. The coefficient
depends explicitly on the selected cell's determinant floor and base norm;
summability of these coefficients is a separate global question. -/
theorem selectedCellCOVDensity_le_separableGaussian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon w ≤
      ((selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
        prior.normalizingConstant * Real.exp (‖x‖ ^ 2 / 2)) *
        (Real.exp (-‖(e w).fst - derivativeRangeProjection
          (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) *
          Real.exp (-‖(e w).snd‖ ^ 2 / 4)) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  let J := selectedCellInverseJacobian data hclean howner hnonescape hne n w
  let N := Real.exp (-‖(e w).fst - derivativeRangeProjection
    (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2))
  let T := Real.exp (-‖(e w).snd‖ ^ 2 / 4)
  let C := Real.exp (‖x‖ ^ 2 / 2)
  let D := (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹
  have hJ : J ≤ D := selectedCellInverseJacobian_le_floor_inv
    data hclean howner hnonescape hne n w hw
  have hJ0 : 0 ≤ J := by unfold J selectedCellInverseJacobian; positivity
  have hD0 : 0 ≤ D := by
    exact inv_nonneg.mpr (selectedCellDeterminantFloor_pos
      data hclean howner hnonescape hne n).le
  have hW : data.gaussianWeight (ψ w) ≤ C * T :=
    selectedCell_gaussianWeight_le_tangentGaussian
      data hclean howner hnonescape hne n w hw
  have hW0 : 0 ≤ data.gaussianWeight (ψ w) := Real.exp_nonneg _
  have hL : residualGaussianLikelihood data epsilon (ψ w) ≤ N :=
    selectedCell_residualGaussianLikelihood_le_projectedGaussian
      data hclean howner hnonescape hne n w hw hepsilon
  have hL0 : 0 ≤ residualGaussianLikelihood data epsilon (ψ w) := Real.exp_nonneg _
  have hN0 : 0 ≤ N := Real.exp_nonneg _
  have hT0 : 0 ≤ T := Real.exp_nonneg _
  have hC0 : 0 ≤ C := Real.exp_nonneg _
  have hp0 : 0 ≤ prior.normalizingConstant := prior.normalizingConstant_pos.le
  change J * ((prior.normalizingConstant * data.gaussianWeight (ψ w)) *
    residualGaussianLikelihood data epsilon (ψ w)) ≤
      (D * prior.normalizingConstant * C) * (N * T)
  calc
    J * ((prior.normalizingConstant * data.gaussianWeight (ψ w)) *
      residualGaussianLikelihood data epsilon (ψ w)) ≤
      D * ((prior.normalizingConstant * (C * T)) * N) := by
        apply mul_le_mul hJ
        · apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hW hp0
          · exact hL
          · exact hL0
          · exact mul_nonneg hp0 (mul_nonneg hC0 hT0)
        · exact mul_nonneg (mul_nonneg hp0 hW0) hL0
        · exact hD0
    _ = (D * prior.normalizingConstant * C) * (N * T) := by ring

/-- The actual full promoted cell has a rank-power likelihood estimate with
an integrable global tangent Gaussian. This discharges both image-base
containment and off-fibre weighted-density premises for one cell; the
displayed coefficient still depends on its base and determinant floor. -/
theorem selectedCell_likelihood_le_global_tangentGaussian_charge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      residualGaussianLikelihood data epsilon z ∂mu) ≤
      (linearProductHaarFactor L : ℝ) *
        (((selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
            prior.normalizingConstant * Real.exp (‖x‖ ^ 2 / 2)) *
          epsilon ^ Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range *
          (∫ a : (fderiv ℝ data.forward x).toLinearMap.range,
            Real.exp (-‖a‖ ^ 2 / 2)) *
          (∫ t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
            Real.exp (-‖t‖ ^ 2 / 4))) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  let G : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker → ℝ :=
    fun t => Real.exp (-‖t‖ ^ 2 / 4)
  let D := (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
    prior.normalizingConstant * Real.exp (‖x‖ ^ 2 / 2)
  have hG : IntegrableOn G Set.univ volume := by
    have h := integrable_realGaussian_norm (V :=
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
        (by norm_num : (0 : ℝ) < 1 / 4)
    have h' : Integrable G volume := by
      convert h using 1
      funext t
      dsimp [G]
      congr 1
      ring
    simpa only [IntegrableOn, Measure.restrict_univ] using h'
  have hD : 0 ≤ D := by
    exact mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (selectedCellDeterminantFloor_pos
        data hclean howner hnonescape hne n).le)
      prior.normalizingConstant_pos.le) (Real.exp_nonneg _)
  have hdom : ∀ p ∈ L '' selectedCellChartImage data hclean howner hnonescape hne n,
      selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon
        (L.symm p) ≤ D *
        (Real.exp (-‖p.1 - derivativeRangeProjection
          (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) * G p.2) := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := hp
    have hpoint := selectedCellCOVDensity_le_separableGaussian
      data hclean howner hnonescape hne n prior hepsilon w hw
    have hfst : (L w).1 = (e w).fst := rfl
    have hsnd : (L w).2 = (e w).snd := rfl
    rw [hfst, hsnd]
    simpa only [L.symm_apply_apply, D, G] using hpoint
  have h := selectedCell_likelihood_le_weighted_offFibre_charge
    data hclean howner hnonescape hne n prior hepsilon hD
    Set.univ MeasurableSet.univ G hG (fun _ => Real.exp_nonneg _)
    (by intro p hp; simp) hdom
  simpa only [D, G, setIntegral_univ, L, e, x] using h

end
end VPSP.N2GaussianTangentTranslationEnvelope20260926

#print axioms VPSP.N2GaussianTangentTranslationEnvelope20260926.gaussianWeight_le_translated_projection_gaussian
#print axioms VPSP.N2GaussianTangentTranslationEnvelope20260926.gaussianWeight_le_Fside_tangent_gaussian
#print axioms VPSP.N2GaussianTangentTranslationEnvelope20260926.selectedCell_gaussianWeight_le_tangentGaussian
#print axioms VPSP.N2GaussianTangentTranslationEnvelope20260926.selectedCellCOVDensity_le_separableGaussian
#print axioms VPSP.N2GaussianTangentTranslationEnvelope20260926.selectedCell_likelihood_le_global_tangentGaussian_charge

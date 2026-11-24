import Research.NoiseSelectedRectification.N2SelectedCellOffFibreWeightedMajorant20260926
import Research.NoiseSelectedRectification.N2SelectedCellGlobalZeroNormalArea20260926

/-! A support obstruction for replacing the full-image tangent Gaussian by a
weight supported on the selected zero section. The selected inverse COV
density is strictly positive throughout the actual curved image, so a
pointwise weighted majorant forces its tangent weight to be positive there. -/

namespace VPSP.N2SelectedOffFibreGqSupportNecessity20260927

open Set MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSLocalCOVCell
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellIntegratedGaussian20260926
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.N2SelectedCellOffFibreWeightedMajorant20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926

noncomputable section

/-- The actual inverse COV density has no zero on its selected chart image. -/
theorem selectedCellCOVDensity_pos_on_image
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (epsilon : ℝ) (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    0 < selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon w := by
  have hfloor : 0 < |(localCOVCellDerivative data hclean
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
      (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
      (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)).det| :=
    lt_of_lt_of_le
      (selectedCellDeterminantFloor_pos data hclean howner hnonescape hne n)
      (selectedCellDeterminantFloor_le_forwardJacobian
        data hclean howner hnonescape hne n w hw)
  have hJ : 0 < selectedCellInverseJacobian data hclean howner hnonescape hne n w := by
    change 0 < |(localCOVCellDerivative data hclean
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
      (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
      (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)).det|⁻¹
    exact inv_pos.mpr hfloor
  unfold selectedCellCOVDensity
  exact mul_pos hJ (mul_pos (mul_pos prior.normalizingConstant_pos (Real.exp_pos _))
    (Real.exp_pos _))

/-- Any finite pointwise normal-Gaussian envelope of the full selected image
must have positive tangent weight at every tangent coordinate it occupies. -/
theorem positive_tangentWeight_of_fullImage_majorant
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (epsilon D : ℝ) (hD : 0 ≤ D)
    (G : (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker → ℝ)
    (hdom :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
      ∀ p ∈ L '' selectedCellChartImage data hclean howner hnonescape hne n,
        selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon
          (L.symm p) ≤ D *
          (Real.exp (-‖p.1 - derivativeRangeProjection
            (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) * G p.2))
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    0 < G (e w).snd := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  have hp : L w ∈ L '' selectedCellChartImage data hclean howner hnonescape hne n :=
    ⟨w, hw, rfl⟩
  have hpos := selectedCellCOVDensity_pos_on_image
    data hclean howner hnonescape hne n prior epsilon w hw
  have hbound := hdom (L w) hp
  rw [L.symm_apply_apply] at hbound
  have hprod : 0 < D * (Real.exp (-‖(L w).1 - derivativeRangeProjection
      (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) * G (L w).2) :=
    lt_of_lt_of_le hpos hbound
  have hG : 0 < G (L w).2 := by
    by_contra hn
    have hGle : G (L w).2 ≤ 0 := le_of_not_gt hn
    have hrhs : D * (Real.exp (-‖(L w).1 - derivativeRangeProjection
        (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) *
        G (L w).2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hGle)
    exact (not_le_of_gt hprod) hrhs
  simpa only [L, ContinuousLinearEquiv.trans_apply,
    WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_snd] using hG

/-- If the proposed tangent weight vanishes outside the owned zero section,
`hdom` entails an additional whole-image landing/incidence certificate. This
is separate from exact principal transport on the zero section itself. -/
theorem fullImage_lands_on_zeroSection_of_supported_majorant
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (epsilon D : ℝ) (hD : 0 ≤ D)
    (G : (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker → ℝ)
    (hsupport : ∀ t, 0 < G t →
      t ∈ selectedZeroNormalSection data hclean howner hnonescape hne n)
    (hdom :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
      ∀ p ∈ L '' selectedCellChartImage data hclean howner hnonescape hne n,
        selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon
          (L.symm p) ≤ D *
          (Real.exp (-‖p.1 - derivativeRangeProjection
            (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) * G p.2)) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    ∀ w ∈ selectedCellChartImage data hclean howner hnonescape hne n,
      (e w).snd ∈ selectedZeroNormalSection data hclean howner hnonescape hne n := by
  dsimp only
  intro w hw
  exact hsupport _ (positive_tangentWeight_of_fullImage_majorant
    data hclean howner hnonescape hne n prior epsilon D hD G hdom w hw)

end
end VPSP.N2SelectedOffFibreGqSupportNecessity20260927

#print axioms VPSP.N2SelectedOffFibreGqSupportNecessity20260927.selectedCellCOVDensity_pos_on_image
#print axioms VPSP.N2SelectedOffFibreGqSupportNecessity20260927.positive_tangentWeight_of_fullImage_majorant
#print axioms VPSP.N2SelectedOffFibreGqSupportNecessity20260927.fullImage_lands_on_zeroSection_of_supported_majorant

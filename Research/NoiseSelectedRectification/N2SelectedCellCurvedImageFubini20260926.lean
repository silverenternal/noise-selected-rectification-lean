import Research.NoiseSelectedRectification.N2SelectedCellIntegratedGaussian20260926
import Research.NoiseSelectedRectification.P2LinearProductRescaling

/-! Exact product Fubini formula for the projected Gaussian on the actual
selected curved chart image. The image indicator remains in the formula. -/

namespace VPSP.N2SelectedCellCurvedImageFubini20260926

open Set MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2LinearProductRescaling
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2SelectedCellIntegratedGaussian20260926
open VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926

noncomputable section

/-- Change the actual selected chart-image Gaussian integral to raw
normal × tangent coordinates, retaining the curved image indicator. -/
theorem selectedCell_projectedGaussianIntegral_eq_iterated_indicator
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) (epsilon : ℝ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    let C := L '' selectedCellChartImage data hclean howner hnonescape hne n
    (∫ w in selectedCellChartImage data hclean howner hnonescape hne n,
      selectedCellProjectedGaussian data hclean howner hnonescape hne n epsilon w) =
      (linearProductHaarFactor L : ℝ) *
        ∫ a, ∫ t, C.indicator
          (fun p => Real.exp (-‖p.1 - derivativeRangeProjection
            (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2))) (a, t) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  let S := selectedCellChartImage data hclean howner hnonescape hne n
  let C := L '' S
  let g := fun p : (fderiv ℝ data.forward x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker =>
    Real.exp (-‖p.1 - derivativeRangeProjection (fderiv ℝ data.forward x)
      data.target‖ ^ 2 / (2 * epsilon ^ 2))
  have hS : MeasurableSet S :=
    measurableSet_nearLevelCanonicalAllocatedCell_chart_image
      data hclean howner hnonescape hne n
  have hC : MeasurableSet C :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  have hSbounded : Bornology.IsBounded S :=
    isBounded_selectedCellChartImage data hclean howner hnonescape hne n
  have hScompact : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hSbounded.closure
  have hCbounded : Bornology.IsBounded C := by
    have hbig : IsCompact (L '' closure S) := hScompact.image L.continuous
    exact hbig.isBounded.subset (image_mono subset_closure)
  have hCcompact : IsCompact (closure C) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hCbounded.closure
  have hgcont : Continuous g := by
    unfold g
    fun_prop
  have hgint : IntegrableOn g C ((volume : Measure _).prod volume) :=
    (hgcont.continuousOn.integrableOn_compact hCcompact).mono_set subset_closure
  have hindicator : Integrable (C.indicator g) ((volume : Measure _).prod volume) :=
    hgint.integrable_indicator hC
  have hpre : L ⁻¹' C = S := by
    ext w
    constructor
    · rintro ⟨v, hv, heq⟩
      exact (L.injective heq).symm ▸ hv
    · intro hw
      exact ⟨w, hw, rfl⟩
  have hfun : (fun w => g (L w)) =
      selectedCellProjectedGaussian data hclean howner hnonescape hne n epsilon := by
    funext w
    rfl
  have htransport := setIntegral_preimage_linearProduct L C g
  rw [hpre, hfun] at htransport
  have hfubini : (∫ p in C, g p ∂((volume : Measure _).prod volume)) =
      ∫ a, ∫ t, C.indicator g (a, t) := by
    rw [← integral_indicator hC]
    exact MeasureTheory.integral_prod (C.indicator g) hindicator
  rw [hfubini] at htransport
  exact htransport

/-- The actual physical cell mass is controlled by the iterated normal ×
tangent Gaussian with the exact curved-image indicator. -/
theorem selectedCell_likelihood_le_iterated_projectedGaussian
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
    let C := L '' selectedCellChartImage data hclean howner hnonescape hne n
    (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      residualGaussianLikelihood data epsilon z ∂mu) ≤
      (((selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
        prior.normalizingConstant) * (linearProductHaarFactor L : ℝ)) *
        ∫ a, ∫ t, C.indicator
          (fun p => Real.exp (-‖p.1 - derivativeRangeProjection
            (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2))) (a, t) := by
  have hbound := selectedCell_likelihood_le_projectedGaussianIntegral
    data hclean howner hnonescape hne n prior hepsilon
  have hfubini := selectedCell_projectedGaussianIntegral_eq_iterated_indicator
    data hclean howner hnonescape hne n epsilon
  rw [hfubini] at hbound
  simpa only [mul_assoc] using hbound

end
end VPSP.N2SelectedCellCurvedImageFubini20260926

#print axioms VPSP.N2SelectedCellCurvedImageFubini20260926.selectedCell_projectedGaussianIntegral_eq_iterated_indicator
#print axioms VPSP.N2SelectedCellCurvedImageFubini20260926.selectedCell_likelihood_le_iterated_projectedGaussian

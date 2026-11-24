import Research.NoiseSelectedRectification.N2SelectedCellCurvedImageFubini20260926
import Research.NoiseSelectedRectification.P2CompactCellGaussianScaling

/-!
A weighted product estimate on the *actual curved image*.  The required
same-tangent-cell containment and off-fibre weighted Jacobian comparison are
explicit geometric certificates.  They cannot be inferred from the zero
section alone.
-/

namespace VPSP.N2SelectedCellOffFibreWeightedMajorant20260926

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2CompactCellGaussianScaling
open VPSP.P2LinearProductRescaling
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.N2SelectedCellProjectedGaussian20260926
open VPSP.N2SelectedCellIntegratedGaussian20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926

noncomputable section

variable {A T : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

/-- A curved finite-noise image may be charged to a fixed tangent base when
its entire off-fibre image stays above that base and its full density has a
uniform weighted normal envelope.  The normal integral supplies the precise
noise power. -/
theorem integral_curvedImage_le_weighted_tangent_charge
    (C : Set (A × T)) (hC : MeasurableSet C)
    (B : Set T) (_hB : MeasurableSet B)
    (F : A × T → ℝ) (hF : IntegrableOn F C ((volume : Measure A).prod volume))
    (G : T → ℝ) (hG : IntegrableOn G B volume)
    (hGnonneg : ∀ t, 0 ≤ G t)
    (hbase : C ⊆ Set.univ ×ˢ B)
    (a0 : A) {epsilon D : ℝ} (hepsilon : 0 < epsilon) (hD : 0 ≤ D)
    (hdom : ∀ p ∈ C, F p ≤ D *
      (Real.exp (-‖p.1 - a0‖ ^ 2 / (2 * epsilon ^ 2)) * G p.2)) :
    (∫ p in C, F p ∂((volume : Measure A).prod volume)) ≤
      D * epsilon ^ Module.finrank ℝ A *
        (∫ a : A, Real.exp (-‖a‖ ^ 2 / 2)) *
          (∫ t in B, G t) := by
  let g : A → ℝ := fun a => Real.exp (-‖a - a0‖ ^ 2 / (2 * epsilon ^ 2))
  have hg : Integrable g volume := integrable_shiftedGaussian a0 hepsilon
  have hprod : IntegrableOn (fun p : A × T => g p.1 * G p.2)
      (Set.univ ×ˢ B) ((volume : Measure A).prod volume) := by
    change Integrable (fun p : A × T => g p.1 * G p.2)
      ((volume.prod volume).restrict (Set.univ ×ˢ B))
    rw [← Measure.prod_restrict]
    exact (hg.integrableOn (s := Set.univ)).mul_prod hG
  have hprodD : IntegrableOn (fun p : A × T => D * (g p.1 * G p.2))
      (Set.univ ×ˢ B) ((volume : Measure A).prod volume) := hprod.const_mul D
  have hprodC : IntegrableOn (fun p : A × T => D * (g p.1 * G p.2))
      C ((volume : Measure A).prod volume) := hprodD.mono_set hbase
  have hpoint : ∀ p ∈ C, F p ≤ D * (g p.1 * G p.2) := hdom
  have hmono := setIntegral_mono_on hF hprodC hC hpoint
  rw [integral_const_mul] at hmono
  have hsubset : (∫ p in C, g p.1 * G p.2
      ∂((volume : Measure A).prod volume)) ≤
      ∫ p in Set.univ ×ˢ B, g p.1 * G p.2
        ∂((volume : Measure A).prod volume) :=
    setIntegral_mono_set hprod (Filter.Eventually.of_forall (fun p =>
      mul_nonneg (Real.exp_nonneg _) (hGnonneg p.2)))
      (Filter.Eventually.of_forall hbase)
  have hfactor : (∫ p in Set.univ ×ˢ B, g p.1 * G p.2
      ∂((volume : Measure A).prod volume)) =
      (∫ a : A, g a) * (∫ t in B, G t) := by
    simpa only [setIntegral_univ] using
      (setIntegral_prod_mul g G Set.univ B
        (μ := (volume : Measure A)) (ν := (volume : Measure T)))
  calc
    (∫ p in C, F p ∂((volume : Measure A).prod volume)) ≤
        D * (∫ p in C, g p.1 * G p.2
          ∂((volume : Measure A).prod volume)) := hmono
    _ ≤ D * (∫ p in Set.univ ×ˢ B, g p.1 * G p.2
          ∂((volume : Measure A).prod volume)) :=
        mul_le_mul_of_nonneg_left hsubset hD
    _ = D * epsilon ^ Module.finrank ℝ A *
          (∫ a : A, Real.exp (-‖a‖ ^ 2 / 2)) *
            (∫ t in B, G t) := by
      rw [hfactor, integral_shiftedGaussian_eq_noise_pow a0 hepsilon]
      ring

/-- The product estimate applied to the exact whole-cell selected inverse COV.
The two explicit geometric premises are image containment over the chosen
same-cell tangent base and weighted off-fibre Jacobian control. -/
theorem selectedCell_likelihood_le_weighted_offFibre_charge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    {epsilon D : ℝ} (hepsilon : 0 < epsilon) (hD : 0 ≤ D)
    (B : Set (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker)
    (hB : MeasurableSet B)
    (G : (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker → ℝ)
    (hG : IntegrableOn G B volume) (hGnonneg : ∀ t, 0 ≤ G t)
    (hbase :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
      L '' selectedCellChartImage data hclean howner hnonescape hne n ⊆ Set.univ ×ˢ B)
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
:
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      residualGaussianLikelihood data epsilon z ∂mu) ≤
      (linearProductHaarFactor L : ℝ) *
        (D * epsilon ^ Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range *
          (∫ a : (fderiv ℝ data.forward x).toLinearMap.range,
            Real.exp (-‖a‖ ^ 2 / 2)) * (∫ t in B, G t)) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  let S := selectedCellChartImage data hclean howner hnonescape hne n
  let C := L '' S
  let F := fun p => selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon
    (L.symm p)
  have hC : MeasurableSet C :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_nearLevelCanonicalAllocatedCell_chart_image
        data hclean howner hnonescape hne n)
  have hSbounded : Bornology.IsBounded S :=
    isBounded_selectedCellChartImage data hclean howner hnonescape hne n
  have hScompact : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hSbounded.closure
  have hCbounded : Bornology.IsBounded C := by
    have hbig : IsCompact (L '' closure S) := hScompact.image L.continuous
    exact hbig.isBounded.subset (image_mono subset_closure)
  have hCcompact : IsCompact (closure C) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hCbounded.closure
  have hFinS : ContinuousOn
      (selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon) S :=
    selectedCellCOVDensity_continuousOn data hclean howner hnonescape hne n prior epsilon
  have hmaps : Set.MapsTo L.symm C S := by
    rintro p ⟨w, hw, rfl⟩
    simpa using hw
  have hFC : ContinuousOn F C := by
    change ContinuousOn
      ((selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon) ∘
        L.symm) C
    exact hFinS.comp L.symm.continuous.continuousOn hmaps
  have hCfinite : ((volume : Measure _).prod volume) C < ∞ :=
    hCbounded.measure_lt_top
  let M : ℝ := (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
    prior.normalizingConstant
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg
      (inv_nonneg.mpr (selectedCellDeterminantFloor_pos
        data hclean howner hnonescape hne n).le)
      prior.normalizingConstant_pos.le
  have hFnonneg : ∀ p ∈ C, 0 ≤ F p := by
    intro p hp
    unfold F selectedCellCOVDensity selectedCellInverseJacobian
    apply mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
    apply mul_nonneg
    · exact mul_nonneg prior.normalizingConstant_pos.le (Real.exp_nonneg _)
    · exact Real.exp_nonneg _
  have hFle : ∀ p ∈ C, F p ≤ M := by
    intro p hp
    have hw : L.symm p ∈ S := hmaps hp
    have hpoint := selectedCell_inverseCOV_integrand_le_projectedGaussian
      data hclean howner hnonescape hne n prior (L.symm p) hw hepsilon
    have hgauss : Real.exp
        (-‖(e (L.symm p)).fst - derivativeRangeProjection
          (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hMul : M * Real.exp
        (-‖(e (L.symm p)).fst - derivativeRangeProjection
          (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) ≤ M := by
      nlinarith [mul_le_mul_of_nonneg_left hgauss hM]
    dsimp [F, selectedCellCOVDensity, M] at hpoint ⊢
    have hbridge : (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
        (prior.normalizingConstant * Real.exp
          (-‖(e (L.symm p)).fst - derivativeRangeProjection
            (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2))) ≤ M := by
      convert hMul using 1; ring
    exact hpoint.trans hbridge
  have hFint : IntegrableOn F C ((volume : Measure _).prod volume) := by
    apply IntegrableOn.of_bound hCfinite (hFC.aestronglyMeasurable hC) M
    filter_upwards [ae_restrict_mem hC] with p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hFnonneg p hp)] using hFle p hp
  have hpre : L ⁻¹' C = S := L.injective.preimage_image S
  have hfun : (fun w => F (L w)) =
      selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon := by
    funext w
    simp [F]
  have htransport := setIntegral_preimage_linearProduct L C F
  rw [hpre, hfun] at htransport
  have hbound := integral_curvedImage_le_weighted_tangent_charge
    C hC B hB F hFint G hG hGnonneg hbase
    (derivativeRangeProjection (fderiv ℝ data.forward x) data.target)
    hepsilon hD hdom
  rw [selectedCell_gaussianLikelihood_inverseCOV
    data hclean howner hnonescape hne n prior epsilon]
  change (∫ w in S, selectedCellCOVDensity data hclean howner hnonescape hne n prior epsilon w) ≤ _
  rw [htransport]
  exact mul_le_mul_of_nonneg_left hbound (linearProductHaarFactor L).coe_nonneg

end
end VPSP.N2SelectedCellOffFibreWeightedMajorant20260926

#print axioms VPSP.N2SelectedCellOffFibreWeightedMajorant20260926.integral_curvedImage_le_weighted_tangent_charge
#print axioms VPSP.N2SelectedCellOffFibreWeightedMajorant20260926.selectedCell_likelihood_le_weighted_offFibre_charge

import Research.NoiseSelectedRectification.N2SelectedCellCurvedImageFubini20260926
import Research.NoiseSelectedRectification.P2CompactCellGaussianScaling

/-! A normal-rank Gaussian power bound for each actual selected promoted
cell, derived through its selected curved coordinate image. -/

namespace VPSP.N2SelectedCellRankPowerFromCurvedImage20260926

open Set MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2CompactCellGaussianScaling
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.N2SelectedCellIntegratedGaussian20260926

noncomputable section

/-- The selected curved image itself yields the correct normal-rank power
for the actual physical cell. The constant is selected-cell-dependent. -/
theorem exists_selectedCell_likelihood_le_noise_pow_rank
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ epsilon : ℝ, 0 < epsilon →
      (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon z ∂mu) ≤
          K * epsilon ^ Module.finrank ℝ
            (fderiv ℝ data.forward
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
                NSRSAmbient d)).toLinearMap.range := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  let S := selectedCellChartImage data hclean howner hnonescape hne n
  let B := closure S
  have hSbounded : Bornology.IsBounded S :=
    isBounded_selectedCellChartImage data hclean howner hnonescape hne n
  have hB : IsCompact B :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hSbounded.closure
  obtain ⟨K₀, hK₀, hgauss⟩ := exists_compactCell_projectedGaussian_bound
    L B hB (derivativeRangeProjection (fderiv ℝ data.forward x) data.target)
  let A := (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
    prior.normalizingConstant
  have hA : 0 ≤ A := mul_nonneg
    (inv_nonneg.mpr (selectedCellDeterminantFloor_pos
      data hclean howner hnonescape hne n).le)
    prior.normalizingConstant_pos.le
  refine ⟨A * K₀, mul_nonneg hA hK₀, ?_⟩
  intro epsilon hepsilon
  let G := selectedCellProjectedGaussian data hclean howner hnonescape hne n epsilon
  have hGcont : Continuous G :=
    continuous_selectedCellProjectedGaussian data hclean howner hnonescape hne n epsilon
  have hGnonneg : ∀ w, 0 ≤ G w := fun _ => Real.exp_nonneg _
  have hmono : (∫ w in S, G w) ≤ ∫ w in B, G w :=
    setIntegral_mono_set (hGcont.continuousOn.integrableOn_compact hB)
      (Filter.Eventually.of_forall hGnonneg)
      (Filter.Eventually.of_forall subset_closure)
  have hbound := selectedCell_likelihood_le_projectedGaussianIntegral
    data hclean howner hnonescape hne n prior hepsilon
  have hgauss' : (∫ w in B, G w) ≤
      K₀ * epsilon ^ Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range := by
    have hfun : (fun w : NSRSAmbient d => Real.exp
        (-‖(L w).fst - derivativeRangeProjection (fderiv ℝ data.forward x)
          data.target‖ ^ 2 / (2 * epsilon ^ 2))) = G := by
      funext w
      rfl
    have h0 := hgauss epsilon hepsilon
    rw [hfun] at h0
    exact h0
  calc
    (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      residualGaussianLikelihood data epsilon z ∂mu) ≤ A * ∫ w in S, G w := hbound
    _ ≤ A * ∫ w in B, G w := mul_le_mul_of_nonneg_left hmono hA
    _ ≤ A * (K₀ * epsilon ^ Module.finrank ℝ
          (fderiv ℝ data.forward x).toLinearMap.range) :=
      mul_le_mul_of_nonneg_left hgauss' hA
    _ = (A * K₀) * epsilon ^ Module.finrank ℝ
          (fderiv ℝ data.forward x).toLinearMap.range := by ring

end
end VPSP.N2SelectedCellRankPowerFromCurvedImage20260926

#print axioms VPSP.N2SelectedCellRankPowerFromCurvedImage20260926.exists_selectedCell_likelihood_le_noise_pow_rank

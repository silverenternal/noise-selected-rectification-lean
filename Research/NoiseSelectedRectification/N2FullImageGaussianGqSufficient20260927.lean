import Research.NoiseSelectedRectification.N2SelectedZeroSectionWeightedGqBudget20260926
import Research.NoiseSelectedRectification.N2GaussianTangentTranslationEnvelope20260926

/-! A checkable geometric route from the positive, full-image tangent
Gaussian envelope to the same selected cell's intrinsic physical Gq charge.
It requires both tangent landing and a reverse Gaussian/area-density bound
on the entire selected zero section. -/

namespace VPSP.N2FullImageGaussianGqSufficient20260927

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSClosedGridTaylor
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926
open VPSP.N2SelectedZeroSectionWeightedGqBudget20260926
open VPSP.N2GaussianTangentTranslationEnvelope20260926

noncomputable section

/-- A sufficient certificate for charging the full-image tangent Gaussian to
the intrinsic `G_q` mass of the *same original selected cell*. The first
premise must cover all tangent coordinates occupied by the curved image. The
second is a reverse area-density estimate on its whole zero section; exact
principal transport alone only gives an identity there, not this estimate. -/
theorem fullImage_tangentGaussian_le_sameCellGq_of_landing_and_reverseArea
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (hdim : Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker = k)
    (B : Set (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker)
    (hlanding : B ⊆ selectedZeroNormalSection data hclean howner hnonescape hne n)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hreverse :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let p0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      ∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne n,
        Real.exp (-‖t‖ ^ 2 / 4) ≤
          K * (selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t *
            data.gaussianWeight (selectedCellEuclideanInverse data hclean howner hnonescape hne n
              (WithLp.toLp 2 (p0.fst, t)))))
    (hgram : ∀ z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n, data.normalGram z ≤ C) :
    (∫⁻ t in B, ENNReal.ofReal (Real.exp (-‖t‖ ^ 2 / 4))
      ∂Measure.euclideanHausdorffMeasure k) ≤
      ENNReal.ofReal K * ENNReal.ofReal C *
        (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
          data hclean howner hnonescape hne n,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let T := selectedZeroNormalSection data hclean howner hnonescape hne n
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 (p0.fst, t))
  let H := fun t => ENNReal.ofReal (selectedZeroSectionAreaDensity
    data hclean howner hnonescape hne n t) *
      ENNReal.ofReal (data.gaussianWeight (f t))
  have hT : MeasurableSet T :=
    measurableSet_selectedZeroNormalSection data hclean howner hnonescape hne n
  have hpoint : ∀ t ∈ T,
      ENNReal.ofReal (Real.exp (-‖t‖ ^ 2 / 4)) ≤ ENNReal.ofReal K * H t := by
    intro t ht
    have h := hreverse t ht
    calc
      ENNReal.ofReal (Real.exp (-‖t‖ ^ 2 / 4)) ≤
          ENNReal.ofReal (K * (selectedZeroSectionAreaDensity
            data hclean howner hnonescape hne n t * data.gaussianWeight (f t))) :=
        ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal K * H t := by
        simp only [H, ENNReal.ofReal_mul hK]
        congr 1
        exact ENNReal.ofReal_mul (by
          unfold selectedZeroSectionAreaDensity
          exact LinearMap.normDet_nonneg _)
  have hfirst : (∫⁻ t in B, ENNReal.ofReal (Real.exp (-‖t‖ ^ 2 / 4))
      ∂Measure.euclideanHausdorffMeasure k) ≤
      ENNReal.ofReal K * selectedZeroCellGaussianArea
        data hclean howner hnonescape hne n := by
    calc
      _ ≤ ∫⁻ t in T, ENNReal.ofReal (Real.exp (-‖t‖ ^ 2 / 4))
          ∂Measure.euclideanHausdorffMeasure k := lintegral_mono_set hlanding
      _ ≤ ∫⁻ t in T, ENNReal.ofReal K * H t
          ∂Measure.euclideanHausdorffMeasure k := by
        apply setLIntegral_mono' hT
        exact hpoint
      _ = ENNReal.ofReal K * selectedZeroCellGaussianArea
          data hclean howner hnonescape hne n := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp only [selectedZeroCellGaussianArea, hdim, H, T, f, p0, x]
  have hsecond := selectedZeroCellGaussianArea_le_cellGq_of_normalGram_bound
    q data hclean howner hnonescape hne n k hdim hC hgram
  calc
    _ ≤ ENNReal.ofReal K * selectedZeroCellGaussianArea
        data hclean howner hnonescape hne n := hfirst
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal C *
        (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
          data hclean howner hnonescape hne n,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k)) :=
      mul_le_mul_right hsecond _
    _ = _ := by ring

end
end VPSP.N2FullImageGaussianGqSufficient20260927

#print axioms VPSP.N2FullImageGaussianGqSufficient20260927.fullImage_tangentGaussian_le_sameCellGq_of_landing_and_reverseArea

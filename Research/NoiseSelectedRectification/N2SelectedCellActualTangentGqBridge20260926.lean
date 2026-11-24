import Research.NoiseSelectedRectification.N2SelectedCellConditionalGramFactor20260926
import Research.NoiseSelectedRectification.N2SelectedCellProjectedGaussian20260926
import Research.NoiseSelectedRectification.N1GenericActualInverseGqDominationBoundary20260925

/-! The selected inverse density in N1 tangent coordinates, on the precise
Euclidean inverse germ where those coordinates describe the selected inverse.
The full selected image still needs a germ containment theorem. -/

namespace VPSP.N2SelectedCellActualTangentGqBridge20260926

open Filter Topology
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualInverseTangentJacobian
open VPSP.P2LinearProductRescaling VPSP.P2LinearProductHaarNormDet
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellProjectedGaussian20260926
open VPSP.N2SelectedCellConditionalGramFactor20260926
open VPSP.N1GenericActualInverseGqDominationBoundary20260925
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

/-- On an actual selected coordinate with strict inverse germ agreement, the
selected ambient Jacobian has exactly the N1 tangent-over-live-normal density. -/
theorem selectedCellInverseJacobian_eq_actualTangent_over_normal
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n)
    (p : RawCoordinate data
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n))
    (hp :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      WithLp.toLp 2 p = e w)
    (hlocal :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 (e w)]
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      ContDiffAt ℝ 1 (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) (e w)) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) (Xi (e w))
    (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
      selectedCellInverseJacobian data hclean howner hnonescape hne n w =
      normalGramFactor (actualTangentMap data hclean x p) /
        normalGramFactor (canonicalNormalRestriction B) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  have hq : WithLp.toLp 2 p ∈
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target := by
    rw [hp]
    exact selectedCell_euclideanCoordinate_mem_chart_target
      data hclean howner hnonescape hne n w hw
  have hfactor := actualInverse_normalGram_eq_tangent_over_residual
    data hclean x p hq (by simpa only [hp] using hlocal)
      (by simpa only [hp] using hc1)
  have hselected := haarFactor_mul_selectedCellInverseJacobian_eq_normalGram_of_germ
    data hclean howner hnonescape hne n w hw hlocal hc1
  dsimp only [x, e, Xi] at hselected ⊢
  rw [hselected]
  change WithLp.toLp 2 p = e w at hp
  rw [hp] at hfactor
  exact hfactor

/-- The same selected density is controlled by the literal N1 `G_q` field
once the explicit same-cell distortion estimate is supplied. -/
theorem selectedCellJacobian_gaussian_le_closedGridGq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n)
    (p : RawCoordinate data
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n))
    (hp :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      WithLp.toLp 2 p = e w)
    (hlocal :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 (e w)]
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 :
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      ContDiffAt ℝ 1 (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) (e w))
    (alpha : ι)
    (hslice :
      actualInverseZeroSlicePoint data hclean
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) p ∈
        data.stratum alpha)
    {C : ℝ} (hC : 0 ≤ C)
    (hdist : HasActualInverseSameCellDistortion data hclean
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) p C) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        selectedCellInverseJacobian data hclean howner hnonescape hne n w *
        data.gaussianWeight
          (selectedCellPhysicalInverse data hclean howner hnonescape hne n w) ≤
      C * closedGridDerivedIntrinsicGqIntegrand q data hclean.1
        (actualInverseZeroSlicePoint data hclean x p) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  have hq : WithLp.toLp 2 p ∈
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target := by
    rw [hp]
    exact selectedCell_euclideanCoordinate_mem_chart_target
      data hclean howner hnonescape hne n w hw
  have hdom := actualInverseJacobian_mul_gaussianWeight_le_closedGridGq
    q data hclean alpha x p hslice hq
      (by simpa only [hp] using hlocal) (by simpa only [hp] using hc1) hC hdist
  have hselected := haarFactor_mul_selectedCellInverseJacobian_eq_normalGram_of_germ
    data hclean howner hnonescape hne n w hw hlocal hc1
  have hpoint := selectedCellPhysicalInverse_eq_euclideanLocalInverse_of_germ
    data hclean howner hnonescape hne n w hlocal
  change selectedCellPhysicalInverse data hclean howner hnonescape hne n w = Xi (e w) at hpoint
  change WithLp.toLp 2 p = e w at hp
  dsimp only [x, e] at hselected ⊢
  rw [hselected, hpoint]
  rw [hp] at hdom
  exact hdom

end
end VPSP.N2SelectedCellActualTangentGqBridge20260926

#print axioms VPSP.N2SelectedCellActualTangentGqBridge20260926.selectedCellInverseJacobian_eq_actualTangent_over_normal
#print axioms VPSP.N2SelectedCellActualTangentGqBridge20260926.selectedCellJacobian_gaussian_le_closedGridGq

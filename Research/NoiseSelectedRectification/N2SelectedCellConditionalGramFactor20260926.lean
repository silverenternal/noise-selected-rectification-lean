import Research.NoiseSelectedRectification.N2SelectedCellPhysicalInverseCOV20260926
import Research.NoiseSelectedRectification.P2N1EuclideanJointJacobianFactorization20260926
import Research.NoiseSelectedRectification.P2LinearProductHaarNormDet

/-! Pointwise N1 Gram transfer to the selected physical inverse. -/

namespace VPSP.N2SelectedCellConditionalGramFactor20260926

open Filter Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2LinearProductRescaling VPSP.P2LinearProductHaarNormDet
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926

noncomputable section

/-- The selected Jacobian becomes the live Euclidean normal Gram after the
fixed linear-product Haar conversion, at any coordinate where the strict
Euclidean inverse has the required germ agreement. -/
theorem haarFactor_mul_selectedCellInverseJacobian_eq_normalGram_of_germ
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n)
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
    (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
      selectedCellInverseJacobian data hclean howner hnonescape hne n w =
        normalGramFactor (fderiv ℝ Xi (e w)) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  have hlocal' : Xi =ᶠ[𝓝 (e w)]
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm := hlocal
  have hc1' : ContDiffAt ℝ 1 Xi (e w) := hc1
  have hψgerm : ψ =ᶠ[𝓝 w] fun v => Xi (e v) := by
    have hpre := hlocal'.comp_tendsto e.continuous.continuousAt
    filter_upwards [hpre] with v hv
    have heq := selectedCellPhysicalInverse_eq_euclideanChart_symm
      data hclean howner hnonescape hne n v
    change ψ v = _ at heq
    have he : e v = WithLp.toLp 2
        ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm v) := rfl
    change Xi (e v) =
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm (e v) at hv
    have heq' : ψ v =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm (e v) := by
      rw [he]
      exact heq
    exact heq'.trans hv.symm
  have hcomp : HasFDerivAt (fun v => Xi (e v))
      ((fderiv ℝ Xi (e w)).comp e.toContinuousLinearMap) w :=
    (hc1'.differentiableAt (by norm_num)).hasFDerivAt.comp w e.hasFDerivAt
  have hψder : fderiv ℝ ψ w = (fderiv ℝ Xi (e w)).comp e.toContinuousLinearMap :=
    (hcomp.congr_of_eventuallyEq hψgerm).fderiv
  have hhaar := haarFactor_mul_abs_det_comp_eq_normalGram e (fderiv ℝ Xi (e w))
  rw [selectedCellInverseJacobian_eq_abs_det_fderiv data hclean howner hnonescape hne n w hw]
  change (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
    |(fderiv ℝ ψ w).det| = normalGramFactor (fderiv ℝ Xi (e w))
  rw [hψder]
  exact hhaar

end
end VPSP.N2SelectedCellConditionalGramFactor20260926

#print axioms VPSP.N2SelectedCellConditionalGramFactor20260926.haarFactor_mul_selectedCellInverseJacobian_eq_normalGram_of_germ

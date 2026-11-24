import Research.NoiseSelectedRectification.N2SelectedCellPhysicalInverseCOV20260926
import Research.NoiseSelectedRectification.P2LinearProductHaarNormDet

/-! An unconditional Euclidean normal-Gram identity for the actual selected
physical inverse, at every point of its actual coordinate image. -/

namespace VPSP.N2SelectedCellIntrinsicInverseGram20260926

set_option maxHeartbeats 800000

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

/-- The exact selected physical inverse, expressed in the Euclidean normal ×
tangent coordinates at the selected base point. -/
def selectedCellEuclideanInverse
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :=
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  fun q => selectedCellPhysicalInverse data hclean howner hnonescape hne n (e.symm q)

/-- No Euclidean IFT inverse germ hypothesis is needed to factor the live
selected Jacobian into a normal Gram; this Gram belongs to the selected
inverse itself. Identifying it with N1's strict `Xi` is a separate step. -/
theorem haarFactor_mul_selectedCellInverseJacobian_eq_selectedNormalGram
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
    (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
      selectedCellInverseJacobian data hclean howner hnonescape hne n w =
        normalGramFactor (fderiv ℝ
          (selectedCellEuclideanInverse data hclean howner hnonescape hne n) (e w)) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  let Xi := selectedCellEuclideanInverse data hclean howner hnonescape hne n
  have hXiEq : Xi = fun q => ψ (e.symm q) := rfl
  have hψ : DifferentiableAt ℝ ψ w :=
    (selectedCellPhysicalInverse_contDiffAt data hclean howner hnonescape hne n w hw).differentiableAt
      (by norm_num)
  have hXi : DifferentiableAt ℝ Xi (e w) := by
    rw [hXiEq]
    have hψ' : DifferentiableAt ℝ ψ (e.symm (e w)) := by
      simpa only [e.symm_apply_apply] using hψ
    exact hψ'.comp (e w) e.symm.differentiableAt
  have hhaar := haarFactor_mul_abs_det_fderiv_comp_eq_normalGram e Xi (e w) hXi
  have hfun : (fun v => Xi (e v)) = ψ := by
    funext v
    rw [hXiEq]
    change ψ (e.symm (e v)) = ψ v
    rw [e.symm_apply_apply]
  rw [hfun, e.symm_apply_apply] at hhaar
  rw [selectedCellInverseJacobian_eq_abs_det_fderiv data hclean howner hnonescape hne n w hw]
  exact hhaar

end
end VPSP.N2SelectedCellIntrinsicInverseGram20260926

#print axioms VPSP.N2SelectedCellIntrinsicInverseGram20260926.haarFactor_mul_selectedCellInverseJacobian_eq_selectedNormalGram

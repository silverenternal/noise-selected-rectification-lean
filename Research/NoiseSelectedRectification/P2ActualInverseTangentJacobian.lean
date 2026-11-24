import Research.NoiseSelectedRectification.P2LinearProductHaarNormDet
import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseDifferential
import Research.NoiseSelectedRectification.P2ActualFullRectangleDCT

namespace VPSP.P2ActualInverseTangentJacobian

open Filter Topology MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseDifferential
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2ActualFullRectangleDCT
open VPSP.P2LinearProductRescaling VPSP.P2LinearProductHaarNormDet

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)

def actualTangentMap (p : RawCoordinate data x) :
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker →L[ℝ] NSRSAmbient d :=
  (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p)).comp (euclideanProductInr _ _)

set_option maxHeartbeats 2000000 in
theorem actualInverse_normalGram_eq_tangent_over_residual
    (p : RawCoordinate data x)
    (hq : WithLp.toLp 2 p ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 (WithLp.toLp 2 p)]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1 (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p)) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) (Xi (WithLp.toLp 2 p))
    normalGramFactor (fderiv ℝ Xi (WithLp.toLp 2 p)) =
      normalGramFactor (actualTangentMap data hclean x p) /
        normalGramFactor (canonicalNormalRestriction B) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) (Xi (WithLp.toLp 2 p))
  let te := fderivLocalInverseTangentEquiv data hclean x (WithLp.toLp 2 p) hq hlocal hc1
  have hmem : ∀ k, (actualTangentMap data hclean x p).toLinearMap k ∈ B.toLinearMap.ker := by
    intro k
    exact (te k).property
  have hcod : (actualTangentMap data hclean x p).toLinearMap.codRestrict B.toLinearMap.ker hmem =
      te.toLinearMap := by
    ext k
    rfl
  have hgram : te.toLinearMap.normDet = (actualTangentMap data hclean x p).toLinearMap.normDet := by
    rw [← hcod]
    exact LinearMap.normDet_codRestrict hmem
  have h := normDet_fderiv_localInverse_eq_inv_normalGram_mul_tangent
    data hclean x (WithLp.toLp 2 p) hq hlocal hc1
  change normalGramFactor (fderiv ℝ Xi (WithLp.toLp 2 p)) =
    (normalGramFactor (canonicalNormalRestriction B))⁻¹ * te.toLinearMap.normDet at h
  rw [hgram] at h
  change normalGramFactor (fderiv ℝ Xi (WithLp.toLp 2 p)) =
    (actualTangentMap data hclean x p).toLinearMap.normDet /
      normalGramFactor (canonicalNormalRestriction B)
  simpa only [div_eq_mul_inv, mul_comm] using h

theorem haarFactor_mul_actualRawMultiplier_eq_tangent_density
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (p : RawCoordinate data x)
    (hq : WithLp.toLp 2 p ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 (WithLp.toLp 2 p)]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1 (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p)) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) (Xi (WithLp.toLp 2 p))
    (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
      actualRawMultiplier hclean prior x p =
      (normalGramFactor (actualTangentMap data hclean x p) /
        normalGramFactor (canonicalNormalRestriction B)) *
        (prior.normalizingConstant * data.gaussianWeight (Xi (WithLp.toLp 2 p))) := by
  dsimp only [actualRawMultiplier]
  rw [← mul_assoc, actualInverse_haarFactor_mul_abs_det_eq_normalGram data hclean x _ hc1,
    actualInverse_normalGram_eq_tangent_over_residual data hclean x p hq hlocal hc1]

end
end VPSP.P2ActualInverseTangentJacobian

#print axioms VPSP.P2ActualInverseTangentJacobian.actualInverse_normalGram_eq_tangent_over_residual
#print axioms VPSP.P2ActualInverseTangentJacobian.haarFactor_mul_actualRawMultiplier_eq_tangent_density

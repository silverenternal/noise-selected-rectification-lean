import Research.NoiseSelectedRectification.P2NSRSFixedLevelSlice
import Research.NoiseSelectedRectification.P2NSRSNormalInverseVolume
import Research.NoiseSelectedRectification.P2NSRSEuclideanNormalTangentAssembly
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Base joint-volume calibration for NSR-S inverse coordinates

The normal and tangential factors in the NSR-S inverse product chart have
different geometric origins. This file records their **joint** base-point
coefficient using the actual fixed-level slice and the actual rank-selected
normal inverse. In particular, no residual-coordinate Jacobian is frozen or
silently identified with the F-side Gram factor.

This is the linear/base node of N1/A4. The variable-point inverse-chart
determinant, compact-cell change of variables, and normal rescaling remain
separate nodes; none is assumed here.
-/

namespace VPSP.P2NSRSBaseJointVolume

open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSFixedLevelSlice
open VPSP.P2NSRSEuclideanNormalTangentAssembly
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSNormalGramBase
open VPSP.P2NSRSNormalInverseVolume

noncomputable section

/-- The actual inverse fixed-level slice has unit tangential metric volume at
its selected base, while the actual inverse normal block has volume
`normalGram⁻¹`. Their product is therefore exactly the intrinsic F-side
Hausdorff coefficient. This is the base version of the normal/tangent
Jacobian cancellation used by the later nonlinear rescaling argument. -/
theorem base_jointSliceNormalVolume_eq_reciprocal_normalGram
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    inverseTangentSliceMetricJacobian data hclean x
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 *
      (rankSelectedNormalRestrictionEquiv data.forward x).symm.toContinuousLinearMap.toLinearMap.normDet =
        (data.normalGram x)⁻¹ := by
  rw [inverseTangentSliceMetricJacobian_base_eq_one, one_mul,
    normDet_rankSelectedNormalRestrictionEquiv_symm_eq_reciprocal_normalGram data alpha hx]

/-- The preceding coefficient is strictly positive on every literal stratum.
This is the exact positivity needed for a future compact-cell evidence floor;
it is a conclusion of the F-side normal Gram, not an extra density field. -/
theorem base_jointSliceNormalVolume_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    0 < inverseTangentSliceMetricJacobian data hclean x
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 *
      (rankSelectedNormalRestrictionEquiv data.forward x).symm.toContinuousLinearMap.toLinearMap.normDet := by
  rw [base_jointSliceNormalVolume_eq_reciprocal_normalGram data hclean alpha hx]
  exact inv_pos.mpr (normalGram_pos_on_stratum data alpha hx)

/-- The strict local inverse constructed directly from the Euclidean
rank-selected residual coordinate has the reciprocal F-side normal Gram as
its full base metric Jacobian.  Unlike the topological partial-homeomorphism,
this inverse germ is typed in the same `WithLp 2` metric as normal Gaussian
integration. -/
theorem normDet_fderiv_euclideanLocalInverse_base_eq_reciprocal_normalGram
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x)
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x)).toLinearMap.normDet =
      (data.normalGram x)⁻¹ := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hfderiv : fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x)
      (euclideanRankSelectedProductCoordinate data.forward hf x x) = e.symm.toContinuousLinearMap := by
    exact (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
      data.forward hf x).hasFDerivAt.fderiv
  rw [hfderiv]
  let a := e.toContinuousLinearMap.toLinearMap.normDet
  let b := e.symm.toContinuousLinearMap.toLinearMap.normDet
  have hdim : Module.finrank ℝ
      (WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) =
      Module.finrank ℝ (NSRSAmbient d) := e.symm.toLinearEquiv.finrank_eq
  have hcomp : e.toContinuousLinearMap.toLinearMap ∘ₗ
      e.symm.toContinuousLinearMap.toLinearMap = LinearMap.id := by
    exact LinearMap.ext fun q => e.apply_symm_apply q
  have hprod : 1 = a * b := by
    rw [← LinearMap.normDet_id (𝕜 := ℝ)
      (U := WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))]
    rw [← hcomp]
    exact LinearMap.normDet_comp_of_finrank_eq _ _ hdim
  have ha : a = data.normalGram x := by
    change (euclideanRankSelectedProductDerivative data.forward hf x).toLinearMap.normDet = _
    rw [normDet_euclideanRankSelectedProductDerivative_eq_normalGramFactor]
    exact (normalGram_eq_trueNormalGram data x).symm
  have hane : a ≠ 0 := by
    rw [ha]
    exact ne_of_gt (normalGram_pos_on_stratum data alpha hx)
  calc
    b = 1 * b := by ring
    _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel₀ hane]
    _ = a⁻¹ * (a * b) := by ring
    _ = a⁻¹ * 1 := by rw [← hprod]
    _ = a⁻¹ := by ring
    _ = (data.normalGram x)⁻¹ := by rw [ha]

end

end VPSP.P2NSRSBaseJointVolume

#print axioms VPSP.P2NSRSBaseJointVolume.base_jointSliceNormalVolume_eq_reciprocal_normalGram
#print axioms VPSP.P2NSRSBaseJointVolume.base_jointSliceNormalVolume_pos
#print axioms VPSP.P2NSRSBaseJointVolume.normDet_fderiv_euclideanLocalInverse_base_eq_reciprocal_normalGram

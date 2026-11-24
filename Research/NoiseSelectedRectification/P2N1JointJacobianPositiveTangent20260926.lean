import Research.NoiseSelectedRectification.P2N1EuclideanJointJacobianFactorization20260926

/-!
# N1 positive tangent Jacobian interface

The joint Jacobian factorisation is often consumed by an area formula, which
needs positivity of the live tangent metric Jacobian.  This file records the
small algebraic interface explicitly: once the actual inverse-chart
Jacobian is known to be positive, positivity transfers through the live
normal-Gram factor.  No fixed-level area or coarea theorem is used here.
-/

namespace VPSP.P2N1JointJacobianPositiveTangent20260926

open Filter Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseDifferential
open VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal

noncomputable section

theorem tangent_normDet_pos_of_fderiv_localInverse_normDet_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q)
    (hDpos : 0 <
      (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q).toLinearMap.normDet) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
    let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q).comp
      (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    let hsubmersion : B.toLinearMap.range = ⊤ :=
      LinearMap.range_eq_top.mpr (fun a => ⟨L a, by
        have hright := fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
          data hclean x q hq hlocal hc1
        have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
            (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
        simpa [B, L, ContinuousLinearMap.comp_apply] using happly⟩)
    let tangentEquiv := fderivLocalInverseTangentEquiv data hclean x q hq hlocal hc1
    tangentEquiv.toContinuousLinearMap.toLinearMap.normDet > 0 := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q).comp
    (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  let hsubmersion : B.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨L a, by
      have hright := fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
        data hclean x q hq hlocal hc1
      have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
          (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
      simpa [B, L, ContinuousLinearMap.comp_apply] using happly⟩
  let tangentEquiv := fderivLocalInverseTangentEquiv data hclean x q hq hlocal hc1
  have hfactor := VPSP.P2N1EuclideanJointJacobianFactorization20260926.normalGram_mul_fderiv_localInverse_normDet_eq_tangent_normDet
    data hclean x q hq hlocal hc1
  have hgram : 0 < normalGramFactor (canonicalNormalRestriction B) :=
    normalGramFactor_canonicalNormalRestriction_pos _
  dsimp [hf, z, B, L, hsubmersion, tangentEquiv] at hfactor ⊢
  rw [← hfactor]
  exact mul_pos hgram hDpos

end
end VPSP.P2N1JointJacobianPositiveTangent20260926

#print axioms VPSP.P2N1JointJacobianPositiveTangent20260926.tangent_normDet_pos_of_fderiv_localInverse_normDet_pos

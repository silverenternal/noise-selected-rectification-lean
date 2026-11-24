import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseDifferential

/-!
# N1 Euclidean joint-Jacobian cancellation

This is a caller-facing multiplicative form of the pointwise Euclidean
joint-chart Jacobian identity.  It keeps the live normal Gram at the physical
inverse point and avoids introducing a quotient before a later area formula.
It is only a local differential statement; no fixed-level area/coarea or
countable posterior assembly is asserted here.
-/

namespace VPSP.P2N1EuclideanJointJacobianFactorization20260926

open Filter Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseDifferential
open VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal

noncomputable section

/-- Multiplicative Euclidean joint-Jacobian cancellation:
`normalGram * normDet(D Xi)` is exactly the metric Jacobian of the live
inverse-chart tangent block.  The normal coefficient is evaluated at the
physical point `Xi q`, and therefore is not frozen at the cell base. -/
theorem normalGram_mul_fderiv_localInverse_normDet_eq_tangent_normDet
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
        (hclean.1.of_le (by norm_num)) x) q) :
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
    let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q
    normalGramFactor (canonicalNormalRestriction B) * D.toLinearMap.normDet =
      tangentEquiv.toContinuousLinearMap.toLinearMap.normDet := by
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
  let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q
  have h := normDet_fderiv_localInverse_eq_inv_normalGram_mul_tangent
    data hclean x q hq hlocal hc1
  dsimp [hf, z, B, L, hsubmersion, tangentEquiv, D] at h ⊢
  rw [h]
  have hpos : 0 < normalGramFactor
      (canonicalNormalRestriction
        (fderiv ℝ (derivativeRangeResidual data.forward x)
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q))) := by
    exact normalGramFactor_canonicalNormalRestriction_pos _
  field_simp

end
end VPSP.P2N1EuclideanJointJacobianFactorization20260926

#print axioms VPSP.P2N1EuclideanJointJacobianFactorization20260926.normalGram_mul_fderiv_localInverse_normDet_eq_tangent_normDet

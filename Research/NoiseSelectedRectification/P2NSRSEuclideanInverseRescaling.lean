import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRegularity

/-!
# Pointwise Euclidean inverse rescaling for NSR-S

The local rank-selected inverse already has a strict derivative at its
literal base coordinate.  This file turns that checked differential fact into
the rescaling limit used by the two-scale posterior calculation.  It is only
a fixed-base, fixed-direction statement: uniformity over a tangent cell and
the Gaussian domination of the resulting family remain separate N1/N2
obligations.

The proof deliberately uses Mathlib's `HasFDerivAt.lim_real`, so the limit is
not inserted as an opaque chart axiom.
-/

namespace VPSP.P2NSRSEuclideanInverseRescaling

open Filter Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

/-- Along every fixed Euclidean residual/tangent direction, the actual
rank-selected local inverse has its verified first-order rescaling limit.
The coefficient is the inverse of the *actual* Euclidean rank-selected
derivative, not a frozen identity map or a user-supplied chart derivative. -/
theorem tendsto_largeScale_euclideanLocalInverse_to_baseDerivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (v : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    Tendsto (fun c : ℝ => c • (Xi (q0 + c⁻¹ • v) - Xi q0)) atTop
      (𝓝 (e.symm v)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hderiv : HasFDerivAt Xi e.symm.toContinuousLinearMap q0 := by
    simpa [Xi, q0, e] using
      (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
        data.forward hf x).hasFDerivAt
  simpa [Xi, q0, e] using hderiv.lim_real v

/-- The same derivative statement in the small-positive-noise scaling used by
the posterior.  This is a literal reparameterisation of the preceding
Fréchet limit, proved through `HasFDerivAt.lim`; no informal substitution
`c=1/epsilon` is left in the proof boundary. -/
theorem tendsto_smallNoise_euclideanLocalInverse_to_baseDerivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (v : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    Tendsto (fun epsilon : ℝ =>
      epsilon⁻¹ • (Xi (q0 + epsilon • v) - Xi q0))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (e.symm v)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hderiv : HasFDerivAt Xi e.symm.toContinuousLinearMap q0 := by
    simpa [Xi, q0, e] using
      (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
        data.forward hf x).hasFDerivAt
  have hlarge : Tendsto (fun c : ℝ =>
      c • (Xi (q0 + c⁻¹ • v) - Xi q0)) atTop (𝓝 (e.symm v)) :=
    hderiv.lim_real v
  have hsmall := hlarge.comp (tendsto_inv_nhdsGT_zero :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop)
  apply hsmall.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  change epsilon⁻¹ • (Xi (q0 + (epsilon⁻¹)⁻¹ • v) - Xi q0) =
    epsilon⁻¹ • (Xi (q0 + epsilon • v) - Xi q0)
  rw [inv_inv]

end

end VPSP.P2NSRSEuclideanInverseRescaling

#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_largeScale_euclideanLocalInverse_to_baseDerivative
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_euclideanLocalInverse_to_baseDerivative

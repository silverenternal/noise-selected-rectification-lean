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

/-- The strict inverse really returns the selected physical base point at its
selected Euclidean coordinate.  Keeping this equality named is important:
the subsequent forward-residual limit is attached to the literal `F`, not to
an abstract inverse germ. -/
theorem euclideanLocalInverse_apply_baseCoordinate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    Xi q0 = x := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  exact (hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
    data.forward hf x).localInverse_apply_image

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

/-- The rescaled *literal forward residual* along the actual inverse chart
converges to the forward derivative applied to the verified inverse
derivative.  The subtraction is written with `data.forward` so the theorem
remains tied to the original residual map; subtracting the fixed target is
an algebraic corollary, not a replacement of the model.

This is still fixed-base and fixed-direction.  It is the analytic input that
the remaining compact-uniform Taylor lemma must promote, rather than a claim
of that uniform promotion. -/
theorem tendsto_smallNoise_forwardAlong_euclideanLocalInverse_to_linear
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
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ •
      (data.forward (Xi (q0 + epsilon • v)) - data.forward (Xi q0)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (fderiv ℝ data.forward x (e.symm v))) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hXi0 : Xi q0 = x :=
    euclideanLocalInverse_apply_baseCoordinate data hclean x
  have hXiDeriv : HasFDerivAt Xi e.symm.toContinuousLinearMap q0 := by
    simpa [Xi, q0, e] using
      (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
        data.forward hf x).hasFDerivAt
  have hforwardDeriv : HasFDerivAt data.forward (fderiv ℝ data.forward x) x :=
    hf.differentiable one_ne_zero x |>.hasFDerivAt
  have hcomp : HasFDerivAt (data.forward ∘ Xi)
      ((fderiv ℝ data.forward x).comp e.symm.toContinuousLinearMap) q0 := by
    have hforwardAtXi : HasFDerivAt data.forward (fderiv ℝ data.forward x) (Xi q0) := by
      simpa [hXi0] using hforwardDeriv
    exact hforwardAtXi.comp q0 hXiDeriv
  have hlarge : Tendsto (fun c : ℝ => c •
      ((data.forward ∘ Xi) (q0 + c⁻¹ • v) - (data.forward ∘ Xi) q0))
      atTop (𝓝 (fderiv ℝ data.forward x (e.symm v))) := by
    simpa [ContinuousLinearMap.comp_apply] using hcomp.lim_real v
  have hsmall := hlarge.comp (tendsto_inv_nhdsGT_zero :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop)
  apply hsmall.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  change epsilon⁻¹ •
      (data.forward (Xi (q0 + (epsilon⁻¹)⁻¹ • v)) - data.forward (Xi q0)) =
    epsilon⁻¹ •
      (data.forward (Xi (q0 + epsilon • v)) - data.forward (Xi q0))
  rw [inv_inv]

end

end VPSP.P2NSRSEuclideanInverseRescaling

#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_largeScale_euclideanLocalInverse_to_baseDerivative
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.euclideanLocalInverse_apply_baseCoordinate
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_euclideanLocalInverse_to_baseDerivative
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_forwardAlong_euclideanLocalInverse_to_linear

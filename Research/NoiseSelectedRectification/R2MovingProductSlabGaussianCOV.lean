import Research.NoiseSelectedRectification.R2MovingProductSlabCell

/-!
# Actual Gaussian COV on a moving R2 product slab

The moving normal/tangent product slab is now known to be a Borel subset of
one literal inverse cell.  Applying the existing local Gaussian COV identity
therefore gives an exact finite-noise identity for the *actual* compatible
prior on its physical image.  The determinant and density remain live.  A
separate comparison is still required to turn this identity into the
product-volume lower bound.
-/

namespace VPSP.R2MovingProductSlabGaussianCOV

open Set Metric MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.R2MovingProductSlabCell

noncomputable section

/-- The `WithLp` presentation used by the local inverse and the ordinary
product presentation used by the product-volume theorem describe literally
the same pulled-back moving slab. -/
theorem movingProductSlab_preimage_eq_rawProductPreimage
    {d m : Nat} {iota : Type*} [Countable iota]
    {data : NSRSFibreSkeleton d m iota}
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d)
    (C0 : Set ((fderiv Real data.forward x).toLinearMap.range ×
      (fderiv Real (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 Real
      (fderiv Real data.forward x).toLinearMap.range
      (fderiv Real (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    e ⁻¹' (WithLp.toLp 2 '' C0) = eRaw ⁻¹' C0 := by
  dsimp only
  let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 Real
    (fderiv Real data.forward x).toLinearMap.range
    (fderiv Real (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  ext w
  constructor
  · rintro ⟨p, hp, heq⟩
    have hraw : p = eRaw w := by
      simpa [eRaw, e] using congrArg (WithLp.prodContinuousLinearEquiv 2 Real
        (fderiv Real data.forward x).toLinearMap.range
        (fderiv Real (derivativeRangeResidual data.forward x) x).toLinearMap.ker) heq
    change eRaw w ∈ C0
    rw [← hraw]
    exact hp
  · intro hw
    refine ⟨eRaw w, hw, ?_⟩
    simp [eRaw, e]

/-- On a common local inverse cell, every sufficiently small moving product
slab has an exact COV formula for actual Gaussian-prior evidence.  This
theorem only establishes the identity: it does not replace the live
Jacobian-density factor by a positive constant. -/
theorem exists_movingProductSlab_actualGaussianCOV
    {d m : Nat} {iota : Type*} [Countable iota]
    {data : NSRSFibreSkeleton d m iota} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : iota) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    ∃ s : Real, 0 < s ∧ ∃ epsilon0 : Real, 0 < epsilon0 ∧
      ∀ epsilon : Real, 0 < epsilon → epsilon ≤ epsilon0 →
        let C0 := closedBall p0.fst epsilon ×ˢ closedBall p0.snd s
        let C := WithLp.toLp 2 '' C0
        (∫ z in Xi '' C, residualGaussianLikelihood data epsilon z ∂mu) =
          ∫ w in e ⁻¹' C,
            |(fderiv Real (fun v => Xi (e v)) w).det| *
              ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
                residualGaussianLikelihood data epsilon (Xi (e w))) := by
  dsimp only
  let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  obtain ⟨s, hs, epsilon0, hepsilon0, hslab⟩ :=
    exists_measurable_movingProductSlab_in_commonInverseCell
      hclean howner prior alpha hx
  refine ⟨s, hs, epsilon0, hepsilon0, ?_⟩
  intro epsilon hepsilon hsmall
  let C0 := closedBall p0.fst epsilon ×ˢ closedBall p0.snd s
  let C := WithLp.toLp 2 '' C0
  obtain ⟨_hinside, hC, himage, hcertificate⟩ := hslab epsilon hepsilon hsmall
  exact integralOn_euclideanLocalInverse_image_residualGaussianLikelihood_eq_gaussianCOV
    hclean prior x C hC
    (fun q hq => (hcertificate q hq).1)
    (fun q hq => (hcertificate q hq).2.1)
    (fun q hq => (hcertificate q hq).2.2)
    epsilon

end
end VPSP.R2MovingProductSlabGaussianCOV

#print axioms VPSP.R2MovingProductSlabGaussianCOV.exists_movingProductSlab_actualGaussianCOV

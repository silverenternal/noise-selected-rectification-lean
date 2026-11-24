import Research.NoiseSelectedRectification.P2ActualWeightedRectangleDCT
import Research.NoiseSelectedRectification.P2LinearProductRescaling
import Research.NoiseSelectedRectification.P2ActualRectangleLimitPositive

namespace VPSP.P2ActualWeightedPhysicalRectangle

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2ActualFullRectangleDCT VPSP.P2FullRectangleRescaledDCT
open VPSP.P2ActualWeightedRectangleDCT
open VPSP.P2LinearProductRescaling

noncomputable section

/-- The full normal-times-tangent asymptotic for actual likelihood mass on
an F-derived owned physical rectangle. The limiting coefficient remains the
actual inverse-chart integral, pending its intrinsic Hausdorff identification. -/
theorem exists_actualPhysicalRectangle_weighted_mass_limit
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
      (fderiv ℝ data.forward x).toLinearMap.range
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    ∃ r : ℝ, 0 < r ∧
      0 < actualRectangleLimit hclean prior x r ∧
      ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      Tendsto (fun epsilon : ℝ =>
        (∫ z in Xi '' (WithLp.ofLp ⁻¹'
          (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
          psi z * residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ data.normalRank x)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((linearProductHaarFactor eRaw : ℝ) * actualWeightedRectangleLimit hclean prior x r psi)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  let eRaw := e.trans eLp
  obtain ⟨r, hr, hgeom, hlimit⟩ := exists_actualRectangle_fullNormal_tangent_weighted_limit
    hclean howner prior alpha hx
  let C0 := closedBall p0.fst r ×ˢ closedBall p0.snd r
  let C := eLp ⁻¹' C0
  have hC0 : MeasurableSet C0 := isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  have hC : MeasurableSet C := hC0.preimage eLp.continuous.measurable
  have htarget : C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) hp).1
  have hagree : ∀ p ∈ C, Xi p = (euclideanRankSelectedProductChart data.forward hf x).symm p := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) hp).2.1
  have hc1 : ∀ p ∈ C, ContDiffAt ℝ 1 Xi p := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) hp).2.2
  have hscalar : Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
      rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
        (actualRawResidual data hclean x) (actualRawMultiplier hclean prior x) epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (actualRectangleLimit hclean prior x r)) := by
    simpa only [actualWeightedRectangleLimit, actualRectangleLimit, mul_one] using
      hlimit (fun _ => 1) continuous_const
  have hpositive := (VPSP.P2ActualRectangleLimitPositive.actualRectangleLimit_pos_of_tendsto
    hclean howner prior alpha hx hr (fun p hp => (hgeom p hp).2.2) hscalar).1
  refine ⟨r, hr, hpositive, ?_⟩
  intro psi hpsi
  have hscaled := (hlimit psi hpsi).const_mul (linearProductHaarFactor eRaw : ℝ)
  apply hscaled.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  symm
  let f : RawCoordinate data x → ℝ := fun p => (actualRawMultiplier hclean prior x p * psi (Xi (WithLp.toLp 2 p))) *
    residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p))
  have hcoord (w : NSRSAmbient d) : WithLp.toLp 2 (eRaw w) = e w := rfl
  have hpoint (w : NSRSAmbient d) : f (eRaw w) =
      |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
          (psi (Xi (e w)) * residualGaussianLikelihood data epsilon (Xi (e w)))) := by
    change ((|(fderiv ℝ (fun v => Xi (e v)) (e.symm (WithLp.toLp 2 (eRaw w)))).det| *
      (prior.normalizingConstant * data.gaussianWeight (Xi (WithLp.toLp 2 (eRaw w))))) *
      psi (Xi (WithLp.toLp 2 (eRaw w)))) *
      residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 (eRaw w))) = _
    rw [hcoord, ContinuousLinearEquiv.symm_apply_apply]
    ring
  have hcov := integralOn_euclideanLocalInverse_image_test_mul_residualGaussianLikelihood_eq_gaussianCOV
    hclean prior x C hC htarget hagree hc1 psi epsilon
  have hmass : (∫ z in Xi '' C, psi z * residualGaussianLikelihood data epsilon z ∂mu) =
      ∫ w in eRaw ⁻¹' C0, f (eRaw w) := by
    rw [hcov]
    simp_rw [hpoint]
    rfl
  have htransport := setIntegral_preimage_div_noise_pow_eq_indicator
    eRaw p0.fst hepsilon C0 hC0 f
  change (∫ z in Xi '' C, psi z * residualGaussianLikelihood data epsilon z ∂mu) /
    epsilon ^ data.normalRank x = _
  rw [hmass]
  convert htransport using 1
  · rfl
  · simp only [rescaledRectangleIntegrand, rescaledRectangle, f,
      actualRawResidual, residualGaussianLikelihood, NSRSFibreSkeleton.residual,
      P2NormalOnlyAffineRescaling.normalAffine, P2FullRectangleRescaledDCT.normalAffine,
      Measure.volume_eq_prod]
    rfl

end
end VPSP.P2ActualWeightedPhysicalRectangle

#print axioms VPSP.P2ActualWeightedPhysicalRectangle.exists_actualPhysicalRectangle_weighted_mass_limit

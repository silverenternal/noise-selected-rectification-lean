import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRescaling
import Research.NoiseSelectedRectification.P2NSRSEuclideanLocalGaussianCOV
import Research.NoiseSelectedRectification.P2NSRSCompactNormalDCT

namespace VPSP.P2ActualInverseNormalDCT

open Filter Topology MeasureTheory Set
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseRegularity
open VPSP.P2NSRSEuclideanInverseRescaling
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

/-- The rescaled actual normal direction has zero tangent block, so this
path keeps the tangent coordinate fixed at the selected base slice. -/
theorem normal_rescaledCoordinate_snd_eq_base
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d)
    (epsilon : ℝ) (u : submersionNormalSpace data.forward x) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    (q0 + epsilon • e (u : NSRSAmbient d)).snd = q0.snd := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  have he := euclideanRankSelectedProductDerivative_normal_add_tangent_apply
    data.forward hf x u (0 : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  have hzero : (euclideanRankSelectedProductDerivativeEquiv data.forward hf x
      (u : NSRSAmbient d)).snd = 0 := by
    change (((euclideanRankSelectedProductDerivativeEquiv data.forward hf x).toContinuousLinearMap)
      (u : NSRSAmbient d)).snd = 0
    rw [coe_euclideanRankSelectedProductDerivativeEquiv]
    have hh := congrArg (fun q => q.snd) he
    simpa only [Submodule.coe_zero, add_zero, WithLp.toLp_snd] using hh
  simp [hzero]

/-- The actual inverse-chart normal slice has a compact-head integral limit
with the live Jacobian, actual Gaussian prior and true residual likelihood.
All uniform chart validity and domination bounds are derived locally. -/
theorem tendsto_integral_actualInverse_normalSlice_liveGaussianCOV
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {M : ℝ} (hM : 0 ≤ M) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
    Tendsto (fun epsilon : ℝ => ∫ u : submersionNormalSpace data.forward x
      in Metric.closedBall 0 M,
      |(fderiv ℝ phi (e.symm (q0 + epsilon • e (u : NSRSAmbient d)))).det| *
        ((prior.normalizingConstant *
            data.gaussianWeight (Xi (q0 + epsilon • e (u : NSRSAmbient d)))) *
          residualGaussianLikelihood data epsilon
            (Xi (q0 + epsilon • e (u : NSRSAmbient d)))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u : submersionNormalSpace data.forward x in Metric.closedBall 0 M,
        |(fderiv ℝ phi (e.symm q0)).det| *
          ((prior.normalizingConstant * data.gaussianWeight x) *
            Real.exp (-(‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2))))) := by
  let N := submersionNormalSpace data.forward x
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  obtain ⟨L, r, epsilon₀, hr, hepsilon₀, hcompact, hmeas, _hlip,
      _htarget, hcell, hvalid⟩ :=
    exists_uniform_scaled_compact_owned_euclideanLocalInverseCell
      data hclean howner alpha hx eRaw.symm (‖e.toContinuousLinearMap‖ * M)
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hM)
  let C := Metric.closedBall q0 r
  let S : Set N := Metric.closedBall 0 M
  let p := fun (epsilon : ℝ) (u : N) => q0 + epsilon • e (u : NSRSAmbient d)
  let weight := fun z => prior.normalizingConstant * data.gaussianWeight z
  let J := fun q => |(fderiv ℝ phi (e.symm q)).det|
  let H := fun q => J q * weight (Xi q)
  have hc1 : ∀ q ∈ C, ContDiffAt ℝ 1 Xi q := fun q hq => (hcell q hq).2.1
  have hXi : ContinuousOn Xi C := fun q hq => (hc1 q hq).continuousAt.continuousWithinAt
  have hJ : ContinuousOn J C := by
    intro q hq
    have hphi : ContDiffAt ℝ 1 phi (e.symm q) := by
      have hXi' : ContDiffAt ℝ 1 Xi (e (e.symm q)) := by simpa using hc1 q hq
      exact hXi'.comp _ e.contDiff.contDiffAt
    exact ((ContinuousLinearMap.continuous_det.continuousAt.comp
      (hphi.continuousAt_fderiv (by norm_num))).abs.comp
        e.symm.continuous.continuousAt).continuousWithinAt
  have hweight : Continuous weight := prior.continuous_gaussianDensity
  have hH : ContinuousOn H C := hJ.mul (hweight.continuousOn.comp hXi (mapsTo_univ _ _))
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hH
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon ∈ Ioc 0 epsilon₀ :=
    Ioc_mem_nhdsGT hepsilon₀
  have hp : ∀ epsilon ∈ Ioc (0 : ℝ) epsilon₀, MapsTo (p epsilon) S C := by
    intro epsilon hepsilon u hu
    apply hvalid epsilon hepsilon.1.le hepsilon.2
    have hu' : ‖u‖ ≤ M := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
    exact (e.toContinuousLinearMap.le_opNorm (u : NSRSAmbient d)).trans
      (mul_le_mul_of_nonneg_left hu' (norm_nonneg _))
  have hpcont : ∀ epsilon, Continuous (p epsilon) := by
    intro epsilon
    exact continuous_const.add
      ((e.continuous.comp (submersionNormalSpace data.forward x).subtypeL.continuous).const_smul epsilon)
  let F := fun (epsilon : ℝ) (u : N) => H (p epsilon u) *
    residualGaussianLikelihood data epsilon (Xi (p epsilon u))
  have hmeasF : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F epsilon) (volume.restrict S) := by
    filter_upwards [hsmall] with epsilon hepsilon
    have hHpath := hH.comp (hpcont epsilon).continuousOn (hp epsilon hepsilon)
    have hXipath := hXi.comp (hpcont epsilon).continuousOn (hp epsilon hepsilon)
    have hlike := (continuous_residualGaussianLikelihood data hclean epsilon).continuousOn.comp
      hXipath (mapsTo_univ _ _)
    exact (hHpath.mul hlike).aestronglyMeasurable hS
  have hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ u : N ∂volume.restrict S, ‖F epsilon u‖ ≤ B := by
    filter_upwards [hsmall] with epsilon hepsilon
    apply ae_restrict_of_forall_mem hS
    intro u hu
    have hlike : residualGaussianLikelihood data epsilon (Xi (p epsilon u)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hlike_nonneg : 0 ≤ residualGaussianLikelihood data epsilon (Xi (p epsilon u)) :=
      Real.exp_nonneg _
    change ‖H (p epsilon u) * residualGaussianLikelihood data epsilon (Xi (p epsilon u))‖ ≤ B
    rw [norm_mul, Real.norm_eq_abs (residualGaussianLikelihood _ _ _),
      abs_of_nonneg hlike_nonneg]
    exact (mul_le_of_le_one_right (norm_nonneg _) hlike).trans
      (hB _ (hp epsilon hepsilon hu))
  have hbound : Integrable (fun _ : N => B) (volume.restrict S) :=
    integrableOn_const (measure_closedBall_lt_top.ne)
  have hc1base : ContDiffAt ℝ 1 Xi q0 := hc1 q0 (Metric.mem_closedBall_self hr.le)
  have hlim : ∀ᵐ u : N ∂volume.restrict S,
      Tendsto (fun epsilon : ℝ => F epsilon u) (𝓝[>] (0 : ℝ))
        (𝓝 (J q0 * (weight x * Real.exp
          (-(‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2))))) := by
    apply ae_of_all
    intro u
    have ht := tendsto_smallNoise_liveCOVIntegrandAlong_euclideanLocalInverse
      data hclean alpha x hx hc1base weight hweight.continuousAt (u : NSRSAmbient d)
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hkernel : Real.exp (-(‖epsilon⁻¹ • data.residual (Xi (p epsilon u))‖ ^ 2 / 2)) =
        residualGaussianLikelihood data epsilon (Xi (p epsilon u)) := by
      congr 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hepsilon)]
      field_simp
    simpa only [F, H, J, p, map_add, map_smul, e.symm_apply_apply, mul_assoc] using
      congrArg (fun z => |(fderiv ℝ phi (e.symm q0 + epsilon • (u : NSRSAmbient d))).det| *
        (weight (Xi (p epsilon u)) * z)) hkernel
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun _ : N => B) hmeasF hdom hbound hlim
  simpa only [F, H, J, p, S, weight, mul_assoc] using hDCT

end
end VPSP.P2ActualInverseNormalDCT

#print axioms VPSP.P2ActualInverseNormalDCT.tendsto_integral_actualInverse_normalSlice_liveGaussianCOV
#print axioms VPSP.P2ActualInverseNormalDCT.normal_rescaledCoordinate_snd_eq_base

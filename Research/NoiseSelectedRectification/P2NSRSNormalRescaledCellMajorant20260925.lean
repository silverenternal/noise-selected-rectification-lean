import Research.NoiseSelectedRectification.P2NSRSCompactNormalDCT

/-!
# Cell-integral majorant for normal-rescaled likelihoods

This file records the strongest unconditional majorant currently available on
normal coordinates.  The normal-scale envelope is independent of noise and
integrable, and dominates the rescaled literal likelihood on every fixed
closed normal ball after one common small-noise threshold.  It is deliberately
not promoted to a physical `Spec`: chart transport and a countable-cell
assembly remain separate obligations.
-/

namespace VPSP.P2NSRSNormalRescaledCellMajorant

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSDerivedNormalScale
open VPSP.P2NSRSDerivedLocalGeometry
open VPSP.P2NSRSResidualCoordinateComparison
open VPSP.P2NSRSNormalGaussianIntegrability
open VPSP.P2NSRSCompactNormalDCT

noncomputable section

/-- On a fixed compact normal head, the noise-dependent rescaled likelihood is
bounded in integral by the same noise-independent normal Gaussian envelope.
The threshold is uniform over the whole head. -/
theorem exists_integralOn_rescaledNormalLikelihood_le_normalScaleEnvelope
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K M : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K) (hM : 0 ≤ M) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ ⦃epsilon : ℝ⦄,
      0 < epsilon → epsilon < epsilon₀ →
      ∫ u in Metric.closedBall 0 M,
        rescaledNormalLikelihood data x epsilon u ≤
      ∫ u in Metric.closedBall 0 M,
        (fun u : submersionNormalSpace data.forward x =>
          Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2)) u := by
  let N := submersionNormalSpace data.forward x
  let S : Set N := Metric.closedBall 0 M
  let bound : N → ℝ := fun u =>
    Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2)
  obtain ⟨epsilon₀, hepsilon₀, hpoint⟩ :=
    exists_uniform_rescaledResidualGaussianKernel_le_normalScaleEnvelope_on_normalBall
      data alpha hx hTaylor hM
  refine ⟨epsilon₀, hepsilon₀, ?_⟩
  intro epsilon hepsilon hsmall
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hcompact : IsCompact S := isCompact_closedBall _ _
  have hbound_integrable : Integrable bound (volume.restrict S) := by
    exact (integrable_normalScaleEnvelope_volume_of_mem_stratum data alpha hx).integrableOn
  have hresidual : Continuous data.residual := by
    exact hC2.continuous.sub continuous_const
  have hscaled : Continuous (fun u : N =>
      x + ((epsilon • u : N) : NSRSAmbient d)) := by
    exact continuous_const.add
      (((N).subtypeL.continuous).const_smul epsilon)
  have hcontinuous : Continuous (rescaledNormalLikelihood data x epsilon) := by
    unfold rescaledNormalLikelihood
    fun_prop
  have hlike_integrable : Integrable (rescaledNormalLikelihood data x epsilon)
      (volume.restrict S) := by
    exact hcontinuous.continuousOn.integrableOn_compact hcompact
  have hdom : ∀ᵐ u : N ∂volume.restrict S,
      rescaledNormalLikelihood data x epsilon u ≤ bound u := by
    apply ae_restrict_of_forall_mem hS
    intro u hu
    have hu_norm : ‖u‖ ≤ M := by
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
    convert hpoint hepsilon hsmall u hu_norm using 1 <;> simp [rescaledNormalLikelihood, bound] <;> ring
  have hle := integral_mono_ae hlike_integrable hbound_integrable hdom
  simpa only [MeasureTheory.integral, bound, S] using hle

/-- The corresponding majorant has finite integral on every compact head and
is bounded by its global normal Gaussian integral.  This is the scalar
cell-integral form that can be consumed by a later physical-chart bridge. -/
theorem integralOn_normalScaleEnvelope_ne_top
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {M : ℝ} (hM : 0 ≤ M) :
    (∫⁻ u : submersionNormalSpace data.forward x in Metric.closedBall 0 M,
      ENNReal.ofReal (Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2))) ≠ ⊤ := by
  have h : IntegrableOn (fun u : submersionNormalSpace data.forward x =>
      Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2))
      (Metric.closedBall 0 M) volume :=
    (integrable_normalScaleEnvelope_volume_of_mem_stratum data alpha hx).integrableOn
  simpa [IntegrableOn, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
    h.lintegral_lt_top.ne

end

end VPSP.P2NSRSNormalRescaledCellMajorant

#print axioms VPSP.P2NSRSNormalRescaledCellMajorant.exists_integralOn_rescaledNormalLikelihood_le_normalScaleEnvelope
#print axioms VPSP.P2NSRSNormalRescaledCellMajorant.integralOn_normalScaleEnvelope_ne_top

import Research.NoiseSelectedRectification.P2NSRSNormalGaussianIntegrability

/-!
# Compact normal-coordinate DCT for NSR-S

This is the genuine local analytic half of normal rescaling.  It proves
dominated convergence on every fixed intrinsic normal ball directly from the
literal residual, the F-derived Taylor certificate, and the derived normal
scale.  It is intentionally prior to the nonlinear inverse-chart transport:
that transport must preserve this verified local statement rather than
replacing it with a separate chart-specific domination hypothesis.
-/

namespace VPSP.P2NSRSCompactNormalDCT

open Filter Topology MeasureTheory Set
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSDerivedLocalGeometry
open VPSP.P2NSRSResidualCoordinateComparison
open VPSP.P2NSRSNormalGaussianIntegrability

noncomputable section

/-- The literal likelihood in a normal coordinate rescaled by positive noise.
No chart is involved: this is the F-side object from which the normal DCT
atom is derived. -/
def rescaledNormalLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) (epsilon : ℝ)
    (u : submersionNormalSpace data.forward x) : ℝ :=
  Real.exp (-((‖data.residual
    (x + ((epsilon • u : submersionNormalSpace data.forward x) : NSRSAmbient d))‖ ^ 2) /
      (2 * epsilon ^ 2)))

/-- The limiting linear normal Gaussian for the same literal derivative. -/
def linearNormalLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d)
    (u : submersionNormalSpace data.forward x) : ℝ :=
  Real.exp (-(‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2))

/-- On every fixed intrinsic normal ball, the real rescaled likelihood
converges in integral to its derivative-normal Gaussian.  The radius is fixed
before noise tends to zero; this is the correct compact-head DCT order and
does not claim control of the expanding normal region. -/
theorem tendsto_integralOn_rescaledNormalLikelihood_to_linear
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K M : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K) (hM : 0 ≤ M) :
    Tendsto
      (fun epsilon : ℝ => ∫ u in Metric.closedBall 0 M,
        rescaledNormalLikelihood data x epsilon u)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (∫ u in Metric.closedBall 0 M, linearNormalLikelihood data x u)) := by
  let N := submersionNormalSpace data.forward x
  let S : Set N := Metric.closedBall 0 M
  let bound : N → ℝ := fun u =>
    Real.exp (-(((VPSP.P2NSRSDerivedNormalScale.derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  obtain ⟨epsilon₀, hepsilon₀, hbound⟩ :=
    exists_uniform_rescaledResidualGaussianKernel_le_normalScaleEnvelope_on_normalBall
      data alpha hx hTaylor hM
  have hsmall : ∀ᶠ epsilon : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      epsilon ∈ Ioc 0 (epsilon₀ / 2) :=
    Ioc_mem_nhdsGT (half_pos hepsilon₀)
  have hbound_integrable : Integrable bound volume := by
    exact integrable_normalScaleEnvelope_volume_of_mem_stratum data alpha hx
  have hmeas : ∀ᶠ epsilon : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (rescaledNormalLikelihood data x epsilon) (volume.restrict S) := by
    filter_upwards [hsmall] with epsilon hepsilon
    have hresidual : Continuous data.residual := by
      exact hC2.continuous.sub continuous_const
    have hscaled : Continuous (fun u : N =>
        x + ((epsilon • u : N) : NSRSAmbient d)) := by
      exact continuous_const.add
        (((submersionNormalSpace data.forward x).subtypeL.continuous).const_smul epsilon)
    have hcontinuous : Continuous (rescaledNormalLikelihood data x epsilon) := by
      unfold rescaledNormalLikelihood
      fun_prop
    exact hcontinuous.aestronglyMeasurable
  have hdom : ∀ᶠ epsilon : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ᵐ u : N ∂volume.restrict S,
        ‖rescaledNormalLikelihood data x epsilon u‖ ≤ bound u := by
    filter_upwards [hsmall] with epsilon hepsilon
    apply ae_restrict_of_forall_mem hS
    intro u hu
    have hu_norm : ‖u‖ ≤ M := by
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
    have hepsilon_lt : epsilon < epsilon₀ :=
      lt_of_le_of_lt hepsilon.2 (half_lt_self hepsilon₀)
    have hle := hbound hepsilon.1 hepsilon_lt u hu_norm
    have hle' : Real.exp (-((‖data.residual
        (x + ((epsilon • u : N) : NSRSAmbient d))‖ ^ 2) / (2 * epsilon ^ 2))) ≤ bound u := by
      simpa only [bound, neg_div] using hle
    simpa only [rescaledNormalLikelihood, bound, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)] using hle'
  have hlimit : ∀ᵐ u : N ∂volume.restrict S,
      Tendsto (fun epsilon : ℝ => rescaledNormalLikelihood data x epsilon u)
        (nhdsWithin (0 : ℝ) (Ioi 0))
        (𝓝 (linearNormalLikelihood data x u)) := by
    apply ae_of_all
    intro u
    simpa [rescaledNormalLikelihood, linearNormalLikelihood] using
      tendsto_rescaledResidualGaussianKernel_to_linearGaussian_of_mem_stratum
        data alpha hx hTaylor u
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound hmeas hdom
    hbound_integrable.restrict hlimit
  simpa only [MeasureTheory.integral] using hDCT

/-- The compact normal DCT remains valid after multiplication by a continuous
slice weight.  This is the local form needed for the prior, bounded test, and
fixed-slice Jacobian factors after an actual chart has supplied them.  The
weight is *not* a new global envelope: its integrability is obtained only on
the fixed closed normal ball, and no claim is made for an expanding normal
region or a countable family of cells. -/
theorem tendsto_integralOn_rescaledNormalLikelihood_mul_continuous_to_linear
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K M : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K) (hM : 0 ≤ M)
    (w : submersionNormalSpace data.forward x → ℝ) (hw : Continuous w) :
    Tendsto
      (fun epsilon : ℝ => ∫ u in Metric.closedBall 0 M,
        rescaledNormalLikelihood data x epsilon u * w u)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (∫ u in Metric.closedBall 0 M,
        linearNormalLikelihood data x u * w u)) := by
  let N := submersionNormalSpace data.forward x
  let S : Set N := Metric.closedBall 0 M
  let bound : N → ℝ := fun u =>
    Real.exp (-(((VPSP.P2NSRSDerivedNormalScale.derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2)
  obtain ⟨epsilon₀, hepsilon₀, hbound⟩ :=
    exists_uniform_rescaledResidualGaussianKernel_le_normalScaleEnvelope_on_normalBall
      data alpha hx hTaylor hM
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hcompact : IsCompact S := isCompact_closedBall _ _
  have hsmall : ∀ᶠ epsilon : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      epsilon ∈ Ioc 0 (epsilon₀ / 2) :=
    Ioc_mem_nhdsGT (half_pos hepsilon₀)
  let b : ℝ := (VPSP.P2NSRSDerivedNormalScale.derivedNormalLowerScale data x / 2) ^ 2 / 2
  have hb : 0 < b := by
    dsimp [b]
    have hsigma : 0 < VPSP.P2NSRSDerivedNormalScale.derivedNormalLowerScale data x :=
      VPSP.P2NSRSDerivedNormalScale.derivedNormalLowerScale_pos data x
    positivity
  have hbound_integrable : Integrable (fun u : N => bound u * |w u|) (volume.restrict S) := by
    have h := integrableOn_realGaussian_norm_mul_continuous (V := N) hb S hcompact
      (fun u => |w u|) hw.abs.continuousOn
    change IntegrableOn (fun u : N => bound u * |w u|) S volume
    convert h using 1
    funext u
    dsimp [bound, b]
    congr 2
    ring
  have hmeas : ∀ᶠ epsilon : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (fun u => rescaledNormalLikelihood data x epsilon u * w u)
        (volume.restrict S) := by
    filter_upwards [hsmall] with epsilon hepsilon
    have hresidual : Continuous data.residual := hC2.continuous.sub continuous_const
    have hscaled : Continuous (fun u : N =>
        x + ((epsilon • u : N) : NSRSAmbient d)) := by
      exact continuous_const.add
        (((submersionNormalSpace data.forward x).subtypeL.continuous).const_smul epsilon)
    have hcontinuous : Continuous (rescaledNormalLikelihood data x epsilon) := by
      unfold rescaledNormalLikelihood
      fun_prop
    exact (hcontinuous.mul hw).aestronglyMeasurable
  have hdom : ∀ᶠ epsilon : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ᵐ u : N ∂volume.restrict S,
        ‖rescaledNormalLikelihood data x epsilon u * w u‖ ≤ bound u * |w u| := by
    filter_upwards [hsmall] with epsilon hepsilon
    apply ae_restrict_of_forall_mem hS
    intro u hu
    have hu_norm : ‖u‖ ≤ M := by
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
    have hepsilon_lt : epsilon < epsilon₀ :=
      lt_of_le_of_lt hepsilon.2 (half_lt_self hepsilon₀)
    have hle := hbound hepsilon.1 hepsilon_lt u hu_norm
    have hle' : rescaledNormalLikelihood data x epsilon u ≤ bound u := by
      simpa only [rescaledNormalLikelihood, bound, neg_div] using hle
    have hnonneg : 0 ≤ rescaledNormalLikelihood data x epsilon u := by
      unfold rescaledNormalLikelihood
      positivity
    calc
      ‖rescaledNormalLikelihood data x epsilon u * w u‖ =
          rescaledNormalLikelihood data x epsilon u * |w u| := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs]
      _ ≤ bound u * |w u| := mul_le_mul_of_nonneg_right hle' (abs_nonneg _)
  have hlimit : ∀ᵐ u : N ∂volume.restrict S,
      Tendsto (fun epsilon : ℝ => rescaledNormalLikelihood data x epsilon u * w u)
        (nhdsWithin (0 : ℝ) (Ioi 0))
        (𝓝 (linearNormalLikelihood data x u * w u)) := by
    apply ae_of_all
    intro u
    exact (tendsto_rescaledResidualGaussianKernel_to_linearGaussian_of_mem_stratum
      data alpha hx hTaylor u).mul tendsto_const_nhds
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun u : N => bound u * |w u|) hmeas hdom hbound_integrable hlimit
  simpa only [MeasureTheory.integral] using hDCT

end

end VPSP.P2NSRSCompactNormalDCT

#print axioms VPSP.P2NSRSCompactNormalDCT.tendsto_integralOn_rescaledNormalLikelihood_to_linear
#print axioms VPSP.P2NSRSCompactNormalDCT.tendsto_integralOn_rescaledNormalLikelihood_mul_continuous_to_linear

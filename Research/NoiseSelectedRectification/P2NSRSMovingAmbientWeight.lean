import Research.NoiseSelectedRectification.P2NSRSCompactNormalDCT

/-! Continuous ambient prior/test weights in the fixed-normal-ball DCT.
See `todo/N3_MOVING_AMBIENT_WEIGHT_BLUEPRINT_20260913.md`.
This does not assert a nonlinear inverse-chart change of variables. -/

namespace VPSP.P2NSRSMovingAmbientWeight

open Filter Topology MeasureTheory Set
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSDerivedLocalGeometry
open VPSP.P2NSRSResidualCoordinateComparison VPSP.P2NSRSCompactNormalDCT

noncomputable section

theorem tendsto_integralOn_rescaledNormalLikelihood_mul_ambientWeight
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K M : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    (w : NSRSAmbient d → ℝ) (hw : Continuous w) :
    Tendsto (fun epsilon : ℝ => ∫ u in Metric.closedBall 0 M,
      rescaledNormalLikelihood data x epsilon u *
        w (x + ((epsilon • u : submersionNormalSpace data.forward x) : NSRSAmbient d)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u in Metric.closedBall 0 M, linearNormalLikelihood data x u * w x)) := by
  let N := submersionNormalSpace data.forward x
  let S : Set N := Metric.closedBall 0 M
  let p : ℝ → N → NSRSAmbient d := fun epsilon u => x + epsilon • (u : NSRSAmbient d)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x M).exists_bound_of_continuousOn hw.continuousOn
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon ∈ Ioc 0 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  have hp : ∀ epsilon ∈ Ioc (0 : ℝ) 1, ∀ u ∈ S, p epsilon u ∈ Metric.closedBall x M := by
    intro epsilon hepsilon u hu
    have hu' : ‖u‖ ≤ M := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hepsilon.1]
    change epsilon * ‖u‖ ≤ M
    exact (mul_le_of_le_one_left (norm_nonneg u) hepsilon.2).trans hu'
  have hmeas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun u : N => rescaledNormalLikelihood data x epsilon u *
        w (p epsilon u)) (volume.restrict S) := by
    apply Eventually.of_forall
    intro epsilon
    have hpcont : Continuous (p epsilon) := continuous_const.add
      (((submersionNormalSpace data.forward x).subtypeL.continuous).const_smul epsilon)
    have hres : Continuous data.residual := hC2.continuous.sub continuous_const
    have hlike : Continuous (rescaledNormalLikelihood data x epsilon) := by
      change Continuous (fun u : N => Real.exp (-(‖data.residual (p epsilon u)‖ ^ 2 /
        (2 * epsilon ^ 2))))
      fun_prop
    exact (hlike.mul (hw.comp hpcont)).aestronglyMeasurable
  have hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ u : N ∂volume.restrict S,
        ‖rescaledNormalLikelihood data x epsilon u * w (p epsilon u)‖ ≤ B := by
    filter_upwards [hsmall] with epsilon hepsilon
    apply ae_restrict_of_forall_mem hS
    intro u hu
    have hlike_nonneg : 0 ≤ rescaledNormalLikelihood data x epsilon u := Real.exp_nonneg _
    have hlike_le : rescaledNormalLikelihood data x epsilon u ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hlike_nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) hlike_le).trans (hB _ (hp epsilon hepsilon u hu))
  have hbound : Integrable (fun _ : N => B) (volume.restrict S) := by
    exact integrableOn_const (measure_closedBall_lt_top.ne)
  have hlimit : ∀ᵐ u : N ∂volume.restrict S,
      Tendsto (fun epsilon : ℝ => rescaledNormalLikelihood data x epsilon u * w (p epsilon u))
        (𝓝[>] (0 : ℝ)) (𝓝 (linearNormalLikelihood data x u * w x)) := by
    apply ae_of_all
    intro u
    have hpoint : Tendsto (fun epsilon : ℝ => p epsilon u) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa [p] using (tendsto_const_nhds.add
        (tendsto_id.mono_left inf_le_left |>.smul tendsto_const_nhds) :
        Tendsto (fun epsilon : ℝ => x + epsilon • (u : NSRSAmbient d))
          (𝓝[>] (0 : ℝ)) (𝓝 (x + (0 : ℝ) • (u : NSRSAmbient d))))
    exact (tendsto_rescaledResidualGaussianKernel_to_linearGaussian_of_mem_stratum
      data alpha hx hTaylor u).mul (hw.continuousAt.tendsto.comp hpoint)
  exact tendsto_integral_filter_of_dominated_convergence (fun _ : N => B)
    hmeas hdom hbound hlimit

end
end VPSP.P2NSRSMovingAmbientWeight

#print axioms VPSP.P2NSRSMovingAmbientWeight.tendsto_integralOn_rescaledNormalLikelihood_mul_ambientWeight

import Research.NoiseSelectedRectification.R7CriticalRootExpLinearComposition20260919

/-!
# Critical scalar root: quantitative composition bridge

The factorisation from `ExpLinearComposition` and the local estimate from
`ExpLinearBound` give an explicit modulus for the ratio/counterterm error.
This is still a fixed-scalar critical-root statement.
-/

namespace VPSP.R7CriticalRootExpQuantitativeBridge20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootLogRatioCorrection20260919
open VPSP.R7CriticalRootExpLinearBound20260919
open VPSP.R7CriticalRootExpLinearComposition20260919

noncomputable section

/-- The exact factorisation and the local exponential modulus yield the
explicit eventual weighted error bound. -/
theorem eventually_critical_root_ratio_sub_exp_counterterm_quantitative_bound
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      |T n / (2 * (n : ℝ)) -
          Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))| ≤
        2 * Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) *
          |Real.log (T n / (2 * (n : ℝ))) -
            Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))| := by
  filter_upwards [
      eventually_critical_root_ratio_sub_exp_counterterm_factorization T hT hroot,
      eventually_critical_root_exp_second_order_remainder_linear_bound T hT hroot]
    with n hfac hlin
  rw [hfac]
  have hnonneg : 0 ≤ Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) :=
    Real.exp_nonneg _
  rw [abs_mul, abs_of_nonneg hnonneg]
  calc
    Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) *
        |Real.exp (Real.log (T n / (2 * (n : ℝ))) -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) - 1| ≤
      Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) *
        (2 * |Real.log (T n / (2 * (n : ℝ))) -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))|) := by
          exact mul_le_mul_of_nonneg_left hlin hnonneg
    _ = 2 * Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) *
        |Real.log (T n / (2 * (n : ℝ))) -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))| := by ring

/-- Since the counterterm converges to one, the weighted bound admits the
uniform eventual simplification `≤ 4 * |d|`. -/
theorem eventually_critical_root_ratio_sub_exp_counterterm_four_modulus
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      |T n / (2 * (n : ℝ)) -
          Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))| ≤
        4 * |Real.log (T n / (2 * (n : ℝ))) -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))| := by
  have hquant := eventually_critical_root_ratio_sub_exp_counterterm_quantitative_bound T hT hroot
  have hcounter : Tendsto (fun n : ℕ =>
      Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))))
      atTop (nhds (1 : ℝ)) := by
    have hratio := tendsto_critical_root_log_ratio T hT hroot
    have hsecond := tendsto_critical_root_log_ratio_second_order T hT hroot
    have hc : Tendsto (fun n : ℕ =>
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) atTop (nhds (0 : ℝ)) := by
      have hs := hratio.sub hsecond
      have heq : (fun n : ℕ =>
          Real.log (T n / (2 * (n : ℝ))) -
            (Real.log (T n / (2 * (n : ℝ))) -
              Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))) =ᶠ[atTop]
          (fun n : ℕ => Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) :=
        Filter.Eventually.of_forall (fun n => by ring)
      have hs0 : Tendsto (fun n : ℕ =>
          Real.log (T n / (2 * (n : ℝ))) -
            (Real.log (T n / (2 * (n : ℝ))) -
              Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))) atTop (nhds 0) := by
        simpa using hs
      exact hs0.congr' heq
    simpa [Function.comp_def] using
      ((Real.continuous_exp.continuousAt.tendsto).comp hc)
  have hevexp : ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) ≤ 2 := by
    have hnh : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), x ≤ 2 := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1)]
        with x hx
      have hdist : dist x (1 : ℝ) < 1 := by simpa [Metric.mem_ball] using hx
      have hxa : |x - 1| < 1 := by simpa [Real.dist_eq] using hdist
      rw [abs_lt] at hxa
      exact (by linarith : x ≤ 2)
    exact hcounter.eventually hnh
  filter_upwards [hquant, hevexp] with n hq he
  have ha : 0 ≤ |Real.log (T n / (2 * (n : ℝ))) -
      Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))| := abs_nonneg _
  have hmul : 0 ≤ (2 - Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))) *
      |Real.log (T n / (2 * (n : ℝ))) -
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))| :=
    mul_nonneg (sub_nonneg.mpr he) ha
  nlinarith [hq, hmul]

end
end VPSP.R7CriticalRootExpQuantitativeBridge20260919

#print axioms VPSP.R7CriticalRootExpQuantitativeBridge20260919.eventually_critical_root_ratio_sub_exp_counterterm_quantitative_bound
#print axioms VPSP.R7CriticalRootExpQuantitativeBridge20260919.eventually_critical_root_ratio_sub_exp_counterterm_four_modulus

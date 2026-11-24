import Research.NoiseSelectedRectification.R7CriticalRootExpSecondOrderBridge20260919

/-!
# Critical scalar log-tail: quantitative exponential remainder

The exponentiated second-order log remainder admits the explicit quadratic error
bound supplied by Mathlib's real exponential estimate.  This remains a
fixed-scalar statement and does not identify a general NSR-S phase.
-/

namespace VPSP.R7CriticalRootExpRemainderBound20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootLogRatioCorrection20260919

noncomputable section

/-- Real exponential has a quadratic remainder on the unit interval. -/
theorem norm_exp_sub_one_sub_id_le_of_abs_le_one {x : ℝ}
    (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x| ≤ x ^ 2 := by
  simpa [Real.norm_eq_abs] using
    (Real.norm_exp_sub_one_sub_id_le (x := x) hx)

/-- Eventually, the exponentiated critical-root second-order remainder has the
explicit quadratic error bound. -/
theorem eventually_critical_root_exp_second_order_remainder_bound
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      |Real.exp (Real.log (T n / (2 * (n : ℝ))) -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) - 1 -
        (Real.log (T n / (2 * (n : ℝ))) -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))| ≤
      (Real.log (T n / (2 * (n : ℝ))) -
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) ^ 2 := by
  have hr : Tendsto (fun n : ℕ =>
      Real.log (T n / (2 * (n : ℝ))) -
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))
      atTop (nhds (0 : ℝ)) :=
    tendsto_critical_root_log_ratio_second_order T hT hroot
  have hev : ∀ᶠ n : ℕ in atTop,
      |Real.log (T n / (2 * (n : ℝ))) -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))| ≤ 1 := by
    have hball : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), x ∈ Metric.ball (0 : ℝ) 1 :=
      Metric.ball_mem_nhds (0 : ℝ) (by norm_num)
    have hle : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), |x| ≤ 1 := by
      filter_upwards [hball] with x hx
      have hdist : dist x (0 : ℝ) < 1 := by simpa [Metric.mem_ball] using hx
      have hdist' : |x| < 1 := by simpa [Real.dist_eq] using hdist
      exact hdist'.le
    exact hr.eventually hle
  filter_upwards [hev] with n hn
  exact norm_exp_sub_one_sub_id_le_of_abs_le_one hn

/-- The quadratic error term itself tends to zero along the critical-root
family, giving a quantitative refinement of the exponentiated limit. -/
theorem tendsto_critical_root_exp_second_order_remainder_quadratic_error
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      (Real.log (T n / (2 * (n : ℝ))) -
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) ^ 2)
      atTop (nhds (0 : ℝ)) := by
  have hr := tendsto_critical_root_log_ratio_second_order T hT hroot
  simpa using hr.pow 2

end
end VPSP.R7CriticalRootExpRemainderBound20260919

#print axioms VPSP.R7CriticalRootExpRemainderBound20260919.norm_exp_sub_one_sub_id_le_of_abs_le_one
#print axioms VPSP.R7CriticalRootExpRemainderBound20260919.eventually_critical_root_exp_second_order_remainder_bound
#print axioms VPSP.R7CriticalRootExpRemainderBound20260919.tendsto_critical_root_exp_second_order_remainder_quadratic_error

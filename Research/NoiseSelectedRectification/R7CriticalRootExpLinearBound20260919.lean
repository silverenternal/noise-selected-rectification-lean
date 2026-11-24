import Research.NoiseSelectedRectification.R7CriticalRootExpRemainderBound20260919

/-!
# Critical scalar log-tail: linear exponential remainder bound

The quadratic exponential remainder combines with the identity
`exp x - 1 = (exp x - 1 - x) + x` to give the useful local estimate
`|exp x - 1| ≤ 2 |x|` whenever `|x| ≤ 1`.  Applied to the selected
critical-root logarithmic remainder this yields an explicit linear modulus
for the exponentiated second-order correction.  This is still a fixed-scalar
statement and does not identify a general NSR-S phase.
-/

namespace VPSP.R7CriticalRootExpLinearBound20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootExpRemainderBound20260919
open VPSP.R7CriticalRootLogRatioCorrection20260919

noncomputable section

/-- A local linear bound for the exponential increment. -/
theorem norm_exp_sub_one_le_two_mul_abs_of_abs_le_one {x : ℝ}
    (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have hquad : |Real.exp x - 1 - x| ≤ x ^ 2 :=
    norm_exp_sub_one_sub_id_le_of_abs_le_one hx
  have habs : 0 ≤ |x| := abs_nonneg x
  have hprod : 0 ≤ |x| * (1 - |x|) :=
    mul_nonneg habs (sub_nonneg.mpr hx)
  have hsq : x ^ 2 ≤ |x| := by
    rw [← sq_abs]
    nlinarith
  calc
    |Real.exp x - 1| = |(Real.exp x - 1 - x) + x| := by
      congr 1
      ring
    _ ≤ |Real.exp x - 1 - x| + |x| := abs_add_le _ _
    _ ≤ x ^ 2 + |x| := by linarith
    _ ≤ 2 * |x| := by nlinarith

/-- Eventually the exponentiated critical-root second-order remainder is
bounded linearly by the absolute logarithmic remainder. -/
theorem eventually_critical_root_exp_second_order_remainder_linear_bound
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      |Real.exp (Real.log (T n / (2 * (n : ℝ))) -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) - 1| ≤
      2 * |Real.log (T n / (2 * (n : ℝ))) -
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))| := by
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
      have hdist : dist x (0 : ℝ) < 1 := by
        simpa [Metric.mem_ball] using hx
      have hdist' : |x| < 1 := by simpa [Real.dist_eq] using hdist
      exact hdist'.le
    exact hr.eventually hle
  filter_upwards [hev] with n hn
  exact norm_exp_sub_one_le_two_mul_abs_of_abs_le_one hn

/-- The linear bound tends to zero, hence the exponentiated remainder itself
converges to one with an explicit vanishing modulus. -/
theorem tendsto_critical_root_exp_second_order_remainder_linear_error
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      2 * |Real.log (T n / (2 * (n : ℝ))) -
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))|)
      atTop (nhds 0) := by
  have hr := tendsto_critical_root_log_ratio_second_order T hT hroot
  have habs : Tendsto (fun x : ℝ => |x|) (nhds (0 : ℝ)) (nhds 0) :=
    by simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
  have habs' := habs.comp hr
  have hscaled := (tendsto_const_nhds (x := (2 : ℝ))).mul habs'
  simpa [Function.comp_def] using hscaled

end
end VPSP.R7CriticalRootExpLinearBound20260919

#print axioms VPSP.R7CriticalRootExpLinearBound20260919.norm_exp_sub_one_le_two_mul_abs_of_abs_le_one
#print axioms VPSP.R7CriticalRootExpLinearBound20260919.eventually_critical_root_exp_second_order_remainder_linear_bound
#print axioms VPSP.R7CriticalRootExpLinearBound20260919.tendsto_critical_root_exp_second_order_remainder_linear_error

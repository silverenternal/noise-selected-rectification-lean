import Research.NoiseSelectedRectification.R7CriticalRootLogRatioCorrection20260919

/-!
# Critical scalar log-tail: exponentiated second-order bridge

The second-order logarithmic remainder can be exponentiated.  For the selected
fixed scalar critical-root family,
`exp (log (T n/(2n)) - log (2n)/(2n)) -> 1`.
This is a change of gauge for the scalar asymptotic only; it makes no claim
about a general NSR-S normalizer or posterior phase.
-/

namespace VPSP.R7CriticalRootExpSecondOrderBridge20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootLogRatioCorrection20260919

noncomputable section

/-- Exponentiating the second-order logarithmic remainder gives a
multiplicative unit limit. -/
theorem tendsto_exp_critical_root_log_ratio_second_order_remainder
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      Real.exp (Real.log (T n / (2 * (n : ℝ))) -
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))))
      atTop (nhds 1) := by
  have hsecond := tendsto_critical_root_log_ratio_second_order T hT hroot
  have hexp : Tendsto (fun x : ℝ => Real.exp x) (nhds (0 : ℝ))
      (nhds (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto
  have hcomp := hexp.comp hsecond
  simpa [Function.comp_def] using hcomp

/-- The exponentiated residual is eventually exactly the normalized ratio
multiplied by the inverse exponential counterterm. -/
theorem eventually_exp_critical_root_log_ratio_second_order_remainder_eq
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.log (T n / (2 * (n : ℝ))) -
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) =
        (T n / (2 * (n : ℝ))) *
          Real.exp (-(Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrootlower :=
    VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
  have hTpos : (0 : ℝ) < T n := by linarith
  rw [Real.exp_sub]
  rw [Real.exp_log (by positivity : 0 < T n / (2 * (n : ℝ)))]
  rw [Real.exp_neg]
  simp [div_eq_mul_inv]

end
end VPSP.R7CriticalRootExpSecondOrderBridge20260919

#print axioms VPSP.R7CriticalRootExpSecondOrderBridge20260919.tendsto_exp_critical_root_log_ratio_second_order_remainder
#print axioms VPSP.R7CriticalRootExpSecondOrderBridge20260919.eventually_exp_critical_root_log_ratio_second_order_remainder_eq

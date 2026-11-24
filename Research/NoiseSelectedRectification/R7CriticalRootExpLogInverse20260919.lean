import Research.NoiseSelectedRectification.R7CriticalRootLogRatioCorrection20260919

/-!
# Critical scalar log-tail: exponential/logarithmic inverse bridge

The logarithmic normalizer correction and its exponential are inverse
descriptions of the same fixed scalar ratio.  These statements are useful
when switching between additive (log) and multiplicative normalizer gauges.
They remain statements about the explicitly selected scalar critical-root
family; no general NSR-S phase or posterior identification is asserted.
-/

namespace VPSP.R7CriticalRootExpLogInverse20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootLogRatioCorrection20260919

noncomputable section

/-- Exponentiating the logarithmic critical-root ratio correction tends to one.
This is the continuous exponential image of the logarithmic correction. -/
theorem tendsto_exp_critical_root_log_ratio
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      Real.exp (Real.log (T n / (2 * (n : ℝ))))) atTop (nhds 1) := by
  have hlog := tendsto_critical_root_log_ratio T hT hroot
  have hexp : Tendsto (fun x : ℝ => Real.exp x) (nhds (0 : ℝ))
      (nhds (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto
  have hcomp := hexp.comp hlog
  simpa [Function.comp_def] using hcomp

/-- The same inverse bridge in the difference-of-logarithms gauge. -/
theorem tendsto_exp_critical_root_log_difference
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      Real.exp (Real.log (T n) - Real.log (2 * (n : ℝ)))) atTop (nhds 1) := by
  have hlog := tendsto_critical_root_log_difference T hT hroot
  have hexp : Tendsto (fun x : ℝ => Real.exp x) (nhds (0 : ℝ))
      (nhds (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto
  have hcomp := hexp.comp hlog
  simpa [Function.comp_def] using hcomp

/-- On the eventual positive tail, exponentiating the log ratio recovers the
ratio exactly.  The theorem makes the inverse bridge explicit before taking
the limit. -/
theorem eventually_exp_log_critical_root_ratio_eq
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.log (T n / (2 * (n : ℝ)))) =
        T n / (2 * (n : ℝ)) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrootlower :=
    VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
  have hTpos : (0 : ℝ) < T n := by linarith
  apply Real.exp_log
  positivity

/-- Exponentiating the log-difference recovers the normalized ratio on the
eventual positive tail. -/
theorem eventually_exp_log_critical_root_difference_eq
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.log (T n) - Real.log (2 * (n : ℝ))) =
        T n / (2 * (n : ℝ)) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrootlower :=
    VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
  have hTpos : (0 : ℝ) < T n := by linarith
  rw [← Real.exp_log (show 0 < T n / (2 * (n : ℝ)) by positivity)]
  rw [Real.log_div hTpos.ne' (by positivity : (2 * (n : ℝ)) ≠ 0)]

end
end VPSP.R7CriticalRootExpLogInverse20260919

#print axioms VPSP.R7CriticalRootExpLogInverse20260919.tendsto_exp_critical_root_log_ratio
#print axioms VPSP.R7CriticalRootExpLogInverse20260919.tendsto_exp_critical_root_log_difference
#print axioms VPSP.R7CriticalRootExpLogInverse20260919.eventually_exp_log_critical_root_ratio_eq
#print axioms VPSP.R7CriticalRootExpLogInverse20260919.eventually_exp_log_critical_root_difference_eq

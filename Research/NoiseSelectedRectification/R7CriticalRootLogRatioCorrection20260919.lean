import Research.NoiseSelectedRectification.R7CriticalRootSecondOrderComposition20260919

/-!
# Critical scalar log-tail: logarithmic ratio/normalizer correction

The selected critical root has leading ratio `T n/(2n) -> 1`.  Applying the
continuous logarithm at the nonzero point `1` gives a kernel-checkable
normalizer correction:

`log (T n/(2n)) -> 0`.

This is deliberately a fixed scalar-family statement.  It does not identify
the logarithm of a general NSR-S normalizer or a posterior phase.
-/

namespace VPSP.R7CriticalRootLogRatioCorrection20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootNatAsymptoticAtom
open VPSP.R7CriticalRootSecondOrderComposition20260919

noncomputable section

/-- The logarithm of the critical-root/linear-scale ratio vanishes. -/
theorem tendsto_critical_root_log_ratio
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      Real.log (T n / (2 * (n : ℝ)))) atTop (nhds 0) := by
  have hratio := tendsto_critical_roots_div_two_mul_nat T hT hroot
  have hlog : Tendsto (fun x : ℝ => Real.log x) (nhds (1 : ℝ))
      (nhds (Real.log (1 : ℝ))) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto
  have hcomp := hlog.comp hratio
  simpa [Function.comp_def] using hcomp

/-- The same correction written as a difference of logarithms, after the
eventual positivity of the selected root has been used to establish the exact
logarithmic quotient identity. -/
theorem tendsto_critical_root_log_difference
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      Real.log (T n) - Real.log (2 * (n : ℝ))) atTop (nhds 0) := by
  have hratio := tendsto_critical_root_log_ratio T hT hroot
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrootlower :=
    VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
  have hTpos : 0 < T n := by linarith
  rw [Real.log_div hTpos.ne' (by positivity : (2 * (n : ℝ)) ≠ 0)]

/-- Second-order logarithmic normalizer correction: the logarithmic ratio has
the same explicit first correction `log (2n)/(2n)` as the root ratio. -/
theorem tendsto_critical_root_log_ratio_second_order
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      Real.log (T n / (2 * (n : ℝ))) -
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) atTop (nhds 0) := by
  have hratio := tendsto_critical_roots_div_two_mul_nat T hT hroot
  have hlin : Tendsto (fun x : ℝ => Real.log x - (x - 1))
      (nhds (1 : ℝ)) (nhds 0) := by
    have hlog :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto
    have hlinid : Tendsto (fun x : ℝ => x - 1)
        (nhds (1 : ℝ)) (nhds (1 - 1)) := by
      exact (continuousAt_id.sub continuousAt_const).tendsto
    have hsub := hlog.sub hlinid
    simpa using hsub
  have hlin_comp := hlin.comp hratio
  have hsecond := tendsto_critical_root_normalized_second_order T hT hroot
  have hsum := hlin_comp.add hsecond
  have hsum' : Tendsto (fun n : ℕ =>
      ((fun x : ℝ => Real.log x - (x - 1))
        (T n / (2 * (n : ℝ))) +
        (T n / (2 * (n : ℝ)) - 1 -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))))
      atTop (nhds (0 + 0)) := by
    simpa [Function.comp_def] using hsum
  have hsum0 : Tendsto (fun n : ℕ =>
      ((fun x : ℝ => Real.log x - (x - 1))
        (T n / (2 * (n : ℝ))) +
        (T n / (2 * (n : ℝ)) - 1 -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))))
      atTop (nhds 0) := by
    simpa using hsum'
  apply hsum0.congr'
  filter_upwards [] with n
  ring

end
end VPSP.R7CriticalRootLogRatioCorrection20260919

#print axioms VPSP.R7CriticalRootLogRatioCorrection20260919.tendsto_critical_root_log_ratio
#print axioms VPSP.R7CriticalRootLogRatioCorrection20260919.tendsto_critical_root_log_difference
#print axioms VPSP.R7CriticalRootLogRatioCorrection20260919.tendsto_critical_root_log_ratio_second_order

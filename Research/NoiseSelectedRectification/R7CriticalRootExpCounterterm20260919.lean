import Research.NoiseSelectedRectification.R7CriticalRootLogRatioCorrection20260919

/-!
# Critical scalar log-tail: exponentiated second-order counterterm

The logarithmic second-order correction can be exponentiated without losing its
fixed-scalar meaning.  For a nonnegative selected critical root `T n`, the
ratio `T n / (2 n)` and the exponential counterterm
`exp (log (2 n) / (2 n))` differ by a quantity tending to zero.  This is a
kernel-checkable scalar asymptotic; it makes no claim about a general NSR-S
normalizer or posterior phase.
-/

namespace VPSP.R7CriticalRootExpCounterterm20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootNatAsymptoticAtom
open VPSP.R7CriticalRootLogRatioCorrection20260919

noncomputable section

/-- Exponentiating the logarithmic counterterm preserves the critical-root
ratio to vanishing additive error. -/
theorem tendsto_critical_root_ratio_sub_exp_counterterm
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      T n / (2 * (n : ℝ)) -
        Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))))
      atTop (nhds 0) := by
  have hlog := tendsto_critical_root_log_ratio T hT hroot
  have hsecond := tendsto_critical_root_log_ratio_second_order T hT hroot
  have hcounter : Tendsto (fun n : ℕ =>
      Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) atTop (nhds 0) := by
    have hsub := hlog.sub hsecond
    have hsub0 : Tendsto (fun n : ℕ =>
        Real.log (T n / (2 * (n : ℝ))) -
          (Real.log (T n / (2 * (n : ℝ))) -
            Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))) atTop (nhds 0) := by
      simpa using hsub
    have heq : (fun n : ℕ =>
        Real.log (T n / (2 * (n : ℝ))) -
          (Real.log (T n / (2 * (n : ℝ))) -
            Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))) =ᶠ[atTop]
        (fun n : ℕ => Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) :=
      Filter.Eventually.of_forall (fun n => by ring)
    have hcounter' := hsub0.congr' heq
    simpa using hcounter' 
  have hexpc : Tendsto (fun n : ℕ =>
      Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))))
      atTop (nhds 1) := by
    simpa [Function.comp_def] using ((Real.continuous_exp.continuousAt).tendsto.comp hcounter)
  have hratio := tendsto_critical_roots_div_two_mul_nat T hT hroot
  have hdiff := hratio.sub hexpc
  simpa using hdiff

end
end VPSP.R7CriticalRootExpCounterterm20260919

#print axioms VPSP.R7CriticalRootExpCounterterm20260919.tendsto_critical_root_ratio_sub_exp_counterterm

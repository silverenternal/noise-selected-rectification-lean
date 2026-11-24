import Research.NoiseSelectedRectification.R7CriticalRootExpLinearBound20260919
import Research.NoiseSelectedRectification.R7CriticalRootExpCounterterm20260919

/-!
# Critical scalar root: composed exponential counterterm interface

This file composes the linear exponential remainder estimate with the
counterterm asymptotic.  It records an exact eventual factorisation of the
ratio error and then derives its vanishing by a product limit.  All statements
remain fixed-scalar critical-root results; no general NSR-S phase is inferred.
-/

namespace VPSP.R7CriticalRootExpLinearComposition20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootLogRatioCorrection20260919
open VPSP.R7CriticalRootExpSecondOrderBridge20260919
open VPSP.R7CriticalRootExpLinearBound20260919
open VPSP.R7CriticalRootExpCounterterm20260919

noncomputable section

/- The exact multiplicative form of the counterterm error. -/
theorem eventually_critical_root_ratio_sub_exp_counterterm_factorization
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      T n / (2 * (n : ℝ)) -
          Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) =
        Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) *
          (Real.exp (Real.log (T n / (2 * (n : ℝ))) -
            Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) - 1) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrootlower :=
    VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
  have hTpos : (0 : ℝ) < T n := by linarith
  let c : ℝ := Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))
  let d : ℝ := Real.log (T n / (2 * (n : ℝ))) - c
  -- Reprove the pointwise bridge directly; this avoids dependence on a
  -- particular eventual-set witness representation.
  have hde : Real.exp d = (T n / (2 * (n : ℝ))) * Real.exp (-c) := by
    dsimp [d, c]
    rw [Real.exp_sub]
    rw [Real.exp_log (by positivity : 0 < T n / (2 * (n : ℝ)))]
    rw [Real.exp_neg]
    simp [div_eq_mul_inv, mul_comm]
  have hprod : Real.exp c * Real.exp d = T n / (2 * (n : ℝ)) := by
    rw [hde]
    calc
      Real.exp c * (T n / (2 * (n : ℝ)) * Real.exp (-c)) =
          (T n / (2 * (n : ℝ))) * (Real.exp c * Real.exp (-c)) := by ring
      _ = T n / (2 * (n : ℝ)) := by
        rw [← Real.exp_add]
        simp
  change T n / (2 * (n : ℝ)) - Real.exp c =
    Real.exp c * (Real.exp d - 1)
  calc
    T n / (2 * (n : ℝ)) - Real.exp c =
        Real.exp c * Real.exp d - Real.exp c := by rw [hprod]
    _ = Real.exp c * (Real.exp d - 1) := by ring

/- The factorised error converges to zero, using the explicit linear modulus. -/
theorem tendsto_critical_root_ratio_sub_exp_counterterm_factorized
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) *
        (Real.exp (Real.log (T n / (2 * (n : ℝ))) -
          Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) - 1))
      atTop (nhds 0) := by
  have hratio :=
    VPSP.R7CriticalRootLogRatioCorrection20260919.tendsto_critical_root_log_ratio
      T hT hroot
  have hsecond := tendsto_critical_root_log_ratio_second_order T hT hroot
  have hcounter : Tendsto (fun n : ℕ =>
      Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) atTop (nhds 0) := by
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
  have he : Tendsto (fun n : ℕ =>
      Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))))
      atTop (nhds 1) := by
    simpa [Function.comp_def] using
      ((Real.continuous_exp.continuousAt.tendsto).comp hcounter)
  have hde := tendsto_exp_critical_root_log_ratio_second_order_remainder T hT hroot
  have hd := hde.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))
  have hprod := he.mul hd
  simpa [Function.comp_def] using hprod

end
end VPSP.R7CriticalRootExpLinearComposition20260919

#print axioms VPSP.R7CriticalRootExpLinearComposition20260919.eventually_critical_root_ratio_sub_exp_counterterm_factorization
#print axioms VPSP.R7CriticalRootExpLinearComposition20260919.tendsto_critical_root_ratio_sub_exp_counterterm_factorized

import Research.NoiseSelectedRectification.R7CriticalNormalizerConvergenceAtom
import Research.NoiseSelectedRectification.R7CriticalRootSecondOrderNatAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalRootUpperAtom

/-!
# Critical scalar log-tail: refined natural-cutoff root expansion

For every nonnegative selected root `T n` of the literal critical equation at
natural cutoff `n`, the exact root identity and the root-scale estimate imply
an additive second-order expansion:
`T n = 2 n + log (2 n) + o(1)`.
This is still a literal scalar-family theorem; it makes no claim for the full
NSR-S phase or for posterior/TV limits.
-/

namespace VPSP.R7CriticalRootSecondOrderRefinedAtom

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalRootUpperAtom
open VPSP.R7CriticalNormalizerConvergenceAtom

noncomputable section

/-- Selected nonnegative critical roots escape to `+∞` along natural cutoffs. -/
theorem tendsto_critical_root_atTop
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto T atTop atTop := by
  refine Filter.tendsto_atTop.2 (fun a => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (a / 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hrootlower :=
    VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
  have hnreal : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : a < 2 * (N : ℝ) := by nlinarith
  exact le_trans (le_of_lt ha) (by nlinarith [hrootlower, hnreal])

/-- The logarithmic correction has the sharp additive expansion
`T n - 2 n - log (2 n) → 0`. -/
theorem tendsto_critical_root_sub_linear_sub_log_nat
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      (T n - 2 * (n : ℝ)) - Real.log (2 * (n : ℝ))) atTop (nhds 0) := by
  have hesc : Tendsto T atTop atTop := tendsto_critical_root_atTop T hT hroot
  have hone : Tendsto (fun n : ℕ => Real.log (T n + 1) - Real.log (T n))
      atTop (nhds 0) := by
    convert (Real.tendsto_log_comp_add_sub_log 1).comp hesc using 1 <;> rfl
  have hscale := tendsto_log_T_sub_log_two_mul_nat T hT hroot
  have hadd := hone.add hscale
  have hsum : Tendsto (fun n : ℕ =>
      Real.log (T n + 1) - Real.log (T n) +
        (Real.log (T n) - Real.log (2 * (n : ℝ)))) atTop (nhds 0) := by
    simpa using hadd
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have heq := critical_root_eq_two_mul_L_add_log (hroot n)
  rw [show T n - 2 * (n : ℝ) = Real.log (1 + T n) by linarith]
  have hpos : 0 < T n := by
    have hrootlower :=
      VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
        (hT n) (hroot n)
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    linarith
  ring_nf at *

/-! The same expansion in the conventional `log n + log 2` form. -/
theorem tendsto_critical_root_sub_linear_sub_log_nat_additive_constant
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      (T n - 2 * (n : ℝ)) - Real.log (n : ℝ)) atTop (nhds (Real.log 2)) := by
  have hmain := tendsto_critical_root_sub_linear_sub_log_nat T hT hroot
  have hsum := hmain.add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.log (2 : ℝ)) atTop (nhds (Real.log 2)))
  have hsum' : Tendsto (fun n : ℕ =>
      (T n - 2 * (n : ℝ)) - Real.log (2 * (n : ℝ)) + Real.log 2)
      atTop (nhds (Real.log 2)) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hlog : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hn0]
  rw [hlog]
  ring

end
end VPSP.R7CriticalRootSecondOrderRefinedAtom

#print axioms VPSP.R7CriticalRootSecondOrderRefinedAtom.tendsto_critical_root_atTop
#print axioms VPSP.R7CriticalRootSecondOrderRefinedAtom.tendsto_critical_root_sub_linear_sub_log_nat

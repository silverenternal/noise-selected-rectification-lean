/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VPSP R7 critical head/tail convergence atom
-/
import Research.NoiseSelectedRectification.R7CriticalNormalizerLogBoundsAtom
import Research.NoiseSelectedRectification.R7CriticalMellinSharpLowerAtom
import Research.NoiseSelectedRectification.R7CriticalTailDecayAtom
import Research.NoiseSelectedRectification.R7CriticalRootNatAsymptoticAtom

/-!
# Critical scalar log-tail: moving-phase bracket event-inequalities

This module records the convergence-half inputs for the
normalizer–truncated-Mellin gap that the blocker document
`R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916` left open.

The literal split used there is
`K(L,1/2) - M(T) = tailActual(T) - headDeficit(T)` with
`0 ≤ headDeficit(T) ≤ 2` and `0 ≤ tailActual(T) ≤ 4/T` (the latter proved in
`R7CriticalTailDecayAtom`).

This module proves the literal event-inequalities that hold at every
selected root:

* `K(n,1/2) - log(2n) ≤ log(T_n/(2n)) + 6` (eventually);
* `K(n,1/2) - log(2n) ≥ -2` (eventually);
* `log(T_n/(2n)) → 0` along any selected literal critical-root sequence.

The blocker doc explicitly states that no single-point limit
`K(n,1/2) - log(2n) → c` is currently proved (the head deficit does not
converge).  This module therefore asserts only the bracket and the
log-scale convergence, NOT a single-point limit.
-/

namespace VPSP.R7CriticalNormalizerConvergenceAtom

open Filter Topology
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalNormalizerHeadBridgeAtom
open VPSP.R7CriticalNormalizerLogBoundsAtom
open VPSP.R7CriticalMellinSharpLowerAtom
open VPSP.R7CriticalTailDecayAtom
open VPSP.R7CriticalRootNatAsymptoticAtom

noncomputable section

/-- The selected root-scale satisfies `2 * n ≤ T n` at every natural cutoff
`n`. -/
private theorem T_n_le_two_mul_nat (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ n : ℕ, 2 * (n : ℝ) ≤ T n :=
  fun n => VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
    (hT_nonneg n) (hroot n)

/-- `log T - log(2n) = log(T/(2n)) → 0` along any selected literal
critical-root sequence at natural cutoff. -/
theorem tendsto_log_T_sub_log_two_mul_nat (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ => Real.log (T n) - Real.log (2 * (n : ℝ)))
      atTop (nhds 0) := by
  have hroot_le := T_n_le_two_mul_nat T hT_nonneg hroot
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < T n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hroot_le n]
  have hT_div : Tendsto (fun n : ℕ => T n / (2 * (n : ℝ))) atTop (nhds 1) :=
    tendsto_critical_roots_div_two_mul_nat T hT_nonneg hroot
  have hlog : Tendsto (fun n : ℕ => Real.log (T n / (2 * (n : ℝ))))
      atTop (𝓝 0) := by
    have hcont := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto
    have hadj : Tendsto (fun n : ℕ => Real.log (T n / (2 * (n : ℝ))))
        atTop (𝓝 (Real.log 1)) := hcont.comp hT_div
    simpa using hadj
  have heq : ∀ᶠ n : ℕ in atTop,
      Real.log (T n) - Real.log (2 * (n : ℝ)) = Real.log (T n / (2 * (n : ℝ))) := by
    filter_upwards [hpos, eventually_gt_atTop 0] with n hnT hnn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hnn
    have hTne : T n ≠ 0 := ne_of_gt hnT
    have hDen : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hDenNe : 2 * (n : ℝ) ≠ 0 := ne_of_gt hDen
    rw [← Real.log_div hTne hDenNe]
  refine Tendsto.congr' (Filter.EventuallyEq.symm heq) hlog

/-- Event-inequality: for all large enough `n`,
`K(n,1/2) - log(2n) ≤ log(T_n/(2n)) + 6`.  This is the literal restatement of
the coarse upper bound `K ≤ log T + 6` from
`R7CriticalNormalizerLogBoundsAtom`. -/
theorem eventually_K_div_le_log_bracket_plus_six (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) - Real.log (2 * (n : ℝ)) ≤
        (Real.log (T n) - Real.log (2 * (n : ℝ))) + 6 := by
  have hroot_le := T_n_le_two_mul_nat T hT_nonneg hroot
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT_one : 1 ≤ T n := by linarith [hroot_le n]
  have hupper := critical_normalizer_log_upper hT_one (hroot n)
  linarith

/-- Event-inequality: for all large enough `n`,
`K(n,1/2) - log(2n) ≥ -2`.  This is the literal restatement of the
unit-leading lower bound `log T - 2 ≤ K` (via
`R7CriticalMellinSharpLowerAtom` and `R7CriticalNormalizerHeadBridgeAtom`)
together with `T ≥ 2n` (from `R7LogTailCriticalRootGrowthAtom`). -/
theorem eventually_K_div_ge_neg_two (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      -2 ≤ scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) - Real.log (2 * (n : ℝ)) := by
  have hroot_le := T_n_le_two_mul_nat T hT_nonneg hroot
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT_one : 1 ≤ T n := by linarith [hroot_le n]
  -- K ≥ log T - 2 (from log_le_criticalMellinMass + the head bridge).
  have hlog_lower := log_le_criticalMellinMass hT_one
  have hbridge := criticalMellinWeight_head_sub_two_le_scalarEquation49K
    hT_one (hroot n)
  -- T ≥ 2n, so log T ≥ log(2n).
  have hT_ge_2n : (T n : ℝ) ≥ 2 * (n : ℝ) := hroot_le n
  have hT_pos : (0 : ℝ) < T n := lt_of_lt_of_le (by positivity) hT_ge_2n
  have hDen_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hlog_T_ge_log_2n : Real.log (T n) ≥ Real.log (2 * (n : ℝ)) :=
  (Real.log_le_log_iff (by positivity) hT_pos).mpr hT_ge_2n
  -- Combine: K ≥ log T - 2 ≥ log(2n) - 2 = log(2n) - 2.
  -- Hence K - log(2n) ≥ -2.
  linarith

/-- **Bridge lemma (literal sandwich bracket).** Combining the three
event-inequalities proved above yields, eventually, the literal envelope

  `-2 ≤ K(n,1/2) - log(2n) ≤ log(T_n/(2n)) + 6`.

The upper envelope tends to `6` along any selected literal critical-root
sequence (not to `0`), because the available upper bound `K ≤ log T + 6`
transports the additive constant `6` through.  Equivalently the
single-sided limit `log(T_n/(2n)) → 0` shows that the upper envelope is
asymptotically `6 + o(1)`, and the lower envelope is the constant `-2`.

Therefore the only asymptotic conclusion this lemma certifies is the
**bounded sandwich bracket**
`eventually_K_sub_log_bracket_bounded` (eventually both envelopes hold
simultaneously), which is exactly the bridge input the blocker document
`R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916` flagged
as missing.  The single-point limit `K(n,1/2) - log(2n) → 0` is **not**
provable from the currently-available coarse upper bound: it would
require the sharper constant `K ≤ log T + o(1)` (or a Mellin-side identity
identifying `log T + 6` exactly), which is not in scope here. -/
theorem eventually_K_sub_log_bracket_bounded (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      -2 ≤ scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) - Real.log (2 * (n : ℝ)) ∧
        scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) - Real.log (2 * (n : ℝ)) ≤
          (Real.log (T n) - Real.log (2 * (n : ℝ))) + 6 := by
  filter_upwards [eventually_K_div_ge_neg_two T hT_nonneg hroot,
    eventually_K_div_le_log_bracket_plus_six T hT_nonneg hroot]
  intro n hn_lower hn_upper
  exact And.intro hn_lower hn_upper

end
end VPSP.R7CriticalNormalizerConvergenceAtom

#print axioms VPSP.R7CriticalNormalizerConvergenceAtom.tendsto_log_T_sub_log_two_mul_nat
#print axioms VPSP.R7CriticalNormalizerConvergenceAtom.eventually_K_div_le_log_bracket_plus_six
#print axioms VPSP.R7CriticalNormalizerConvergenceAtom.eventually_K_div_ge_neg_two
#print axioms VPSP.R7CriticalNormalizerConvergenceAtom.eventually_K_sub_log_bracket_bounded
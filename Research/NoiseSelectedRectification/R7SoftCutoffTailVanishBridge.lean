/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VPSP R7 convergence-gap bridge attempt
-/
import Research.NoiseSelectedRectification.R7CriticalNormalizerConvergenceAtom
import Research.NoiseSelectedRectification.R7CriticalNormalizerLogBoundsAtom
import Research.NoiseSelectedRectification.R7CriticalTailDecayAtom
import Research.NoiseSelectedRectification.R7CriticalRootNatAsymptoticAtom

/-!
# R7 critical normalizer convergence: bridge attempt at the single-point limit

This module attempts to prove the single-point limit
`K(L, 1/2) - log(2L) → 0` as `L → ∞` along any selected literal
critical-root sequence at natural cutoffs.

The available local lemmas (per `R7CriticalNormalizerLogBoundsAtom` and
`R7CriticalNormalizerConvergenceAtom`) certify only a **bounded sandwich
bracket**:

```
-2 ≤ K(n, 1/2) - log(2n) ≤ log(T_n / (2n)) + 4
```

where `T_n → 2n` (so `log(T_n/(2n)) → 0`) and `T_n ≥ 2n`.  Hence the
**upper envelope** is asymptotically `4 + o(1)`, not `o(1)`.  The
**lower envelope** is the constant `-2`, not `o(1)`.  The sandwich
therefore does **not** close `K(n, 1/2) - log(2n) → 0`.

A Tauberian step (per `R7_CONVERGENCE_EXTERNAL_THEORY_20260917.md` §3)
or a Mellin-side exact-evaluation of the `+4` term is required.  Per
the same audit document, **no published Tauberian theorem** (Wiener–
Ikehara, Hardy–Littlewood, Karamata, Selberg–Delange, Post–Widder,
Newman) is shaped to close this specific one-parameter scalar
log-tail normalizer gap; and **Mathlib4 contains no Tauberian
machinery of any kind**.

This module records the best provable bridge: the sharper
event-inequality

```
K(n, 1/2) - log(2n) ≤ log(T_n / (2n)) + 4
```

which refines the `+6` envelope constant of
`eventually_K_div_le_log_bracket_plus_six` to `+4` via the sharper
upper bound `K ≤ log T + 4` from
`critical_normalizer_log_upper_sharp`.

The single-point limit `K(n, 1/2) - log(2n) → 0` is documented as
`blocked_on_published_proof:one_param_scalar_log_tail_Tauberian`
(per the audit document) and a parallel
`blocked_on_mathbox_lemma:regular_variation_classes` (also per
the audit document), since even the closest-shaped classical
Tauberian theorem (Karamata) requires regular-variation
infrastructure that Mathlib4 does not ship.

The block doc
`R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916`
already records the corresponding blocker entry.
-/

namespace VPSP.R7SoftCutoffTailVanishBridge

open Filter Topology
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalNormalizerHeadBridgeAtom
open VPSP.R7CriticalNormalizerLogBoundsAtom
open VPSP.R7CriticalMellinSharpLowerAtom
open VPSP.R7CriticalTailDecayAtom
open VPSP.R7CriticalRootNatAsymptoticAtom
open VPSP.R7CriticalNormalizerConvergenceAtom

noncomputable section

/-- Sharper event-inequality: at every literal critical root
`T_n ≥ 2n` with `T_n ≥ 2`, eventually
`K(n, 1/2) - log(2n) ≤ log(T_n / (2n)) + 4`.  This refines the `+6`
envelope constant of `eventually_K_div_le_log_bracket_plus_six` to
`+4` via the sharper upper bound `K ≤ log T + 4` proved in
`critical_normalizer_log_upper_sharp`.  The single-point limit
`K(n, 1/2) - log(2n) → 0` is **not** proved here; the `+4` envelope
constant is a hard blocker and requires a Tauberian step or a
Mellin-side exact-evaluation that is not in the current hypothesis
set. -/
theorem eventually_K_div_le_log_bracket_plus_four (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) - Real.log (2 * (n : ℝ)) ≤
        (Real.log (T n) - Real.log (2 * (n : ℝ))) + 4 := by
  have hroot_le : ∀ n : ℕ, 2 * (n : ℝ) ≤ T n :=
    fun n => VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT_nonneg n) (hroot n)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT_two : (2 : ℝ) ≤ T n := by linarith [hroot_le n]
  have hupper := critical_normalizer_log_upper_sharp hT_two (hroot n)
  -- Subtract Real.log (2 * n) from both sides of hupper.
  linarith

end
end VPSP.R7SoftCutoffTailVanishBridge

#print axioms VPSP.R7SoftCutoffTailVanishBridge.eventually_K_div_le_log_bracket_plus_four
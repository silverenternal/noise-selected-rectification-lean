# R7 critical-root exponentiated second-order bridge — evidence (2026-09-19)

## Scope

`R7CriticalRootExpSecondOrderBridge20260919.lean` is a fixed-scalar,
natural-cutoff theorem.  Assume `T : ℕ → ℝ` is nonnegative and satisfies the
literal critical equation
`scalarLogTailPhase 1 (n : ℝ) (1/2) (T n) = 0` for every `n`.

## Kernel-checked results

The module proves:

* `tendsto_exp_critical_root_log_ratio_second_order`:
  `exp (log (T n/(2n)) - log(2n)/(2n)) → 1`;
* `eventually_exp_critical_root_log_ratio_second_order_remainder_eq`:
  on the eventual positive tail, the preceding expression is exactly
  `(T n/(2n)) * exp (-(log(2n)/(2n)))`.

The first statement is obtained by composing the existing second-order
log-ratio limit with continuity of `Real.exp`.  The second uses eventual
positivity of `T n` from the critical-root lower bound, `exp_sub`,
`exp_log`, and `exp_neg`.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/R7CriticalRootExpSecondOrderBridge20260919.lean
# succeeds; #print axioms reports only propext, Classical.choice, Quot.sound
```

The module is imported by `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.

## Boundary

This is a scalar gauge conversion and does not prove a general NSR-S
normalizer, posterior, moving-matrix phase bridge, or noncompact theorem.
R7 therefore remains `priority_unverified`.

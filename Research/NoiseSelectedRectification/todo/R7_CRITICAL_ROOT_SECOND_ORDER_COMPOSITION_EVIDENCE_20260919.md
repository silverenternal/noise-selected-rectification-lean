# R7 critical-root normalized second-order composition (2026-09-19)

## Artifact

`Research.NoiseSelectedRectification.R7CriticalRootSecondOrderComposition20260919`

## Kernel-checked result

For every selected nonnegative literal critical root family `T : ℕ → ℝ` satisfying
`scalarLogTailPhase 1 (n : ℝ) (1/2) (T n) = 0`, the module proves

```text
T n / (2*n) - 1 - log (2*n)/(2*n)  →  0.
```

The same module also proves the reciprocal-scale composition

```text
T n * (n/T n - 1/2) + log (2*n)/2  →  0.
```

This records the logarithmic counterterm on the reciprocal normalization via
an exact algebraic identity and positivity of the selected root.

The proof divides the previously checked additive expansion
`T n - 2*n - log (2*n) → 0` by the denominator `2*n → +∞`; the final identity is
verified pointwise for positive natural indices. The declaration has no
`sorryAx` (only standard classical/propositional axioms reported by `#print axioms`).

## Scope and status

These are fixed scalar critical-family normalization theorems. They do not
identify an NSR-S moving phase, posterior law, branch prefactor, or total
variation limit. R7 therefore remains `priority_unverified`; the theorem is
registered as a reusable hard-proof atom for a future phase bridge.

## Verification commands

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalRootSecondOrderComposition20260919.lean
lake build Research.NoiseSelectedRectification.R7CriticalRootSecondOrderComposition20260919
```

# R7 critical-root exponential linear composition (2026-09-19)

## Status

`passed` as a kernel-checked fixed-scalar atom. This file does not claim a
general NSR-S normalizer or phase theorem.

## Theorem artifact

`R7CriticalRootExpLinearComposition20260919.lean` proves, for a nonnegative
selected critical root `T` satisfying the scalar root equation:

1. Eventually,
   `T n/(2n) - exp(c n) = exp(c n) * (exp(d n) - 1)`, where
   `c n = log(2n)/(2n)` and `d n = log(T n/(2n)) - c n`.
2. The factorized error tends to zero. The proof composes the second-order
   exponential bridge (`exp d n -> 1`) with the counterterm limit (`exp c n ->
   1`) via `Tendsto.mul` and subtraction of the constant one.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/R7CriticalRootExpLinearComposition20260919.lean
lake build Research.NoiseSelectedRectification.R7CriticalRootExpLinearComposition20260919
```

Both commands pass. The file is imported by `scripts/NSRTrustedBoundary.lean`
and listed in `lakefile.lean`; printed theorem axioms contain only the usual
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

## Scope boundary

The result is limited to the explicitly selected scalar critical-root family.
It supplies a compositional error interface for R7 but does not identify an
NSR-S allocation, posterior, or moving-matrix phase.

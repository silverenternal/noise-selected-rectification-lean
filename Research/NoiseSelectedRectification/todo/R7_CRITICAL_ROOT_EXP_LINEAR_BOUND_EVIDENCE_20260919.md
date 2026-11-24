# R7 critical-root exponential linear remainder evidence (2026-09-19)

## Registered atom

`R7CriticalRootExpLinearBound20260919.lean` is imported by the project
`lakefile.lean` and by `scripts/NSRTrustedBoundary.lean`.

## Kernel-checked claims

1. For every real `x` with `|x| ≤ 1`, `|exp x - 1| ≤ 2 |x|`.
2. For any nonnegative critical-root family satisfying the exact scalar root
   equation, the exponentiated second-order logarithmic remainder eventually
   obeys the same linear bound.
3. The linear modulus
   `2 |log(T_n/(2n)) - log(2n)/(2n)|` tends to zero.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/R7CriticalRootExpLinearBound20260919.lean
```

The result is a fixed-scalar critical-root refinement and does not identify a
general NSR-S phase, posterior, or moving-matrix limit.

# R7 critical-root exponential quantitative bridge (2026-09-19)

## Status

`passed` as a kernel-checked fixed-scalar quantitative atom. This file does
not claim a general NSR-S normalizer or phase theorem.

## Theorem artifact

`R7CriticalRootExpQuantitativeBridge20260919.lean` composes the exact
factorisation and the local exponential modulus to prove, eventually,

```text
|T n/(2n) - exp(log(2n)/(2n))|
  ≤ 2 exp(log(2n)/(2n))
      * |log(T n/(2n)) - log(2n)/(2n)|.
```

Since the counterterm tends to one, it also proves the uniform eventual
four-modulus estimate obtained by replacing the exponential prefactor by 2.
Both statements apply to nonnegative selected critical roots satisfying the
explicit scalar root equation.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/R7CriticalRootExpQuantitativeBridge20260919.lean
lake build Research.NoiseSelectedRectification.R7CriticalRootExpQuantitativeBridge20260919
```

Both commands pass. The declarations are imported by
`scripts/NSRTrustedBoundary.lean` and listed in `lakefile.lean`; printed
axioms contain only `propext`, `Classical.choice`, and `Quot.sound`, with no
`sorryAx`.

## Scope boundary

The result is limited to the explicitly selected scalar critical-root family.
It is a quantitative R7 error interface, not an NSR-S allocation,
posterior, or moving-matrix phase theorem.

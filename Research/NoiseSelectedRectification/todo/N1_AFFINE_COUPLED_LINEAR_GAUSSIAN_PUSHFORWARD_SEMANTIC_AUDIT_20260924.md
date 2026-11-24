# N1 affine coupled linear Gaussian pushforward semantic audit (2026-09-24)

## Status

`passed_scoped` by focused kernel replay; registration and aggregate replay
are pending.

## Literal-law audit

The source is exactly `affineNormalizedCoupledMeasure`; the observable is
exactly `(a,t) ↦ s*a+r*t`. The producer is the registered shear pushforward to
the literal product of two `gaussianReal 0 (1/2)` laws.

## Measure-level construction

Each scaled product projection is identified by `Measure.map_map`, the exact
projection pushforward, and `gaussianReal_map_const_mul`. Their independence
comes from `indepFun_prod₀`. The sum law is then obtained from
`gaussianReal_add_gaussianReal_of_indepFun`, not from uniqueness of MGFs.

The component variance parameters add to

```text
s²/2 + (r-s)²/2 = s²-s*r+r²/2.
```

## Degenerate branch

Mathlib's scaling and independent-sum theorems include zero variance. The
draft additionally states that the final variance is zero exactly when
`s=r=0`; in that case the target `gaussianReal 0 0` is definitionally the
Dirac law at zero. No positive-variance division is used.

## Boundary

The theorem concerns only the explicit normalized second-stage coupled law.
It does not identify a live selected posterior.

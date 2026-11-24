# N1 affine coupled joint MGF semantic audit (2026-09-24)

## Status

`passed_scoped` by focused kernel replay; registration and aggregate replay
are pending.

## Literal producer

The source is exactly `affineNormalizedCoupledMeasure`. The only joint-law
input is the checked pushforward of `(a,t)` by `(a,t) ↦ (a+t,t)` to the
product of two `N(0,1/2)` measures.

## Formula audit

Writing `x=a+t`, one has `a=x-t` and therefore

```text
s*a + r*t = s*x + (r-s)*t.
```

The two product factors contribute MGFs

```text
exp(s²u²/4),
exp((r-s)²u²/4).
```

Their product is the claimed exponential. The doubled variance form expands
to `2s²-2sr+r²`, so the variance is `s²-sr+r²/2`, matching the already checked
variances and covariance.

## Boundary

This checked module makes no conditional-law assertion and does not identify
a live selected posterior.

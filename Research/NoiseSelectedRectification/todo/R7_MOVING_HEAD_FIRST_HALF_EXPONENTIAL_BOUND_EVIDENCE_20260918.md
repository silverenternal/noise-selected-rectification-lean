# R7 literal first-half exponential decay bound (2026-09-18)

`R7MovingHeadFirstHalfExponentialBound20260918.lean` proves a genuinely
quantitative estimate for the actual critical equation-(49) deficit.  For a
nonnegative root pair `(L,T)`,

```text
∫₀^(T/2) loss(L,t) dt
  ≤ ((1+T) exp(-T/2) / 2) · M,
```

where `M` is the already established finite root-free mass
`criticalUniformHeadMass`.  The proof uses the exact root-normalized
pointwise bound, `t ≤ T/2 ⇒ exp(t-T) ≤ exp(-T/2)`, and monotonicity of the
nonnegative kernel integral.  The exported declaration has no `sorryAx`.

This closes the first-half *vanishing* mechanism whenever the root scale
`T → ∞`, since the explicit prefactor is exponentially decaying up to a
linear factor.  It does not control the second half `[T/2,T]`; consequently
the full moving deficit and R7 gate remain unresolved (`priority_unverified`).

The module is registered in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.

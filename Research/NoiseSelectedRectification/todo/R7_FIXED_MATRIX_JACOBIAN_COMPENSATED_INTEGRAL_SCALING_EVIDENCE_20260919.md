# R7 integrated Jacobian-compensated scaling evidence (2026-09-19)

`R7FixedMatrixJacobianCompensatedIntegralScaling20260919.lean` descends the
pointwise scalar covariance of the compensated affine kernel through the
Bochner integral:

```text
∫ J(r • A,s,c,x) dx = |r|^q ∫ J(A,s*r^2,c,x) dx.
```

It also proves that, for positive precision and an invertible fixed matrix,
the precision-scaled integral of the rescaled branch is the universal Gaussian
constant `(2*pi)^(q/2)`. The second statement uses the determinant homogeneity
of `r • A` and the exact compensated normalizer theorem. These are finite
fixed-matrix identities and do not assert a moving-matrix, singular, or
nonlinear NSR-S result.

Focused verification from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixJacobianCompensatedIntegralScaling20260919.lean
```

The replay succeeds; `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound` (no `sorryAx`). R7 remains
`priority_unverified`.

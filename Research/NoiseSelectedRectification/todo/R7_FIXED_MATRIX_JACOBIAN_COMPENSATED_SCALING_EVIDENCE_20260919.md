# R7 Jacobian-compensated scalar scaling evidence (2026-09-19)

`R7FixedMatrixJacobianCompensatedScaling20260919.lean` proves the exact
pointwise covariance law

```text
jacobianCompensatedKernel (r • A) s c x
  = |r|^q * jacobianCompensatedKernel A (s * r^2) c x.
```

The proof combines `Matrix.det_smul`, the absolute-value power law, and the
quadratic Gram-energy scaling atom. It is valid for arbitrary real `r`,
without an invertibility assumption, because it is pointwise. It does not
identify an x-dependent matrix field, a moving-scale limit, or the nonlinear
NSR-S normalizer.

Focused verification from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixJacobianCompensatedScaling20260919.lean
```

The focused replay succeeds; `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound` (no `sorryAx`). R7 therefore remains
`priority_unverified`.

# R7 fixed-matrix Jacobian-compensated normalizer evidence (2026-09-19)

## Artifact

`R7FixedMatrixJacobianCompensatedNormalizer20260919.lean` defines
`jacobianCompensatedKernel A s c x := |det A| * affinePrecisionKernel A s c x`.

## Kernel-checked claims

For `s > 0` and `det A ≠ 0`, the exact fibre integral is
`∫ x, jacobianCompensatedKernel A s c x = commonPrecisionNormalizer q s`.
Thus the inverse absolute determinant from fixed Gaussian integration is
cancelled by the Jacobian factor. After multiplying by `(sqrt s)^q`, the
mass is exactly `(2*pi)^(q/2)`, independent of `A`, `s`, and `c`. For two
non-singular fixed matrices `A,B`, the compensated masses for `A*B` and `A`
are equal.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixJacobianCompensatedNormalizer20260919.lean
```

`#print axioms` for all three theorems reports only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

## Scope boundary

This is a finite fixed-matrix Jacobian/normalizer identity. It does not prove
an x-dependent NSR-S matrix-field change of variables, singular-branch
integrability, moving-scale asymptotics, or a posterior/TV theorem. R7
therefore remains `priority_unverified`.

# R7 Jacobian-compensated fixed-matrix composition (2026-09-21)

`R7FixedMatrixJacobianCompensatedComposition20260919.lean` is registered in
`lakefile.lean` and in the transitive trusted boundary.  It proves two exact
finite-dimensional identities:

* scalar rescaling commutes with right matrix composition under the integrated
  Jacobian-compensated kernel, with factor `|r|^q` and precision `s*r^2`;
* when `s > 0`, `r ≠ 0`, and both square matrices are invertible, the
  rescaled composed integral has the common value `(2*pi)^(q/2)` after the
  stated precision normalization.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixJacobianCompensatedComposition20260919.lean
```

The exported theorems' axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`.

This is a fixed-matrix, finite-dimensional composition identity.  It does not
supply a moving-matrix phase bridge, posterior or total-variation limit, or a
general NSR-S result.  R7 remains `priority_unverified`.

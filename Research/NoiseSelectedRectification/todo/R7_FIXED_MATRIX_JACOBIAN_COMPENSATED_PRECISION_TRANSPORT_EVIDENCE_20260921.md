# R7 fixed-matrix Jacobian-compensated precision transport (2026-09-21)

`R7FixedMatrixJacobianCompensatedPrecisionTransport20260921.lean` registers
an exact normalizer transport law for one fixed invertible normal matrix. For
positive `s` and nonzero `r`, it proves

```text
|r|^q ∫ J(A, s*r^2, c, x) dx = ∫ J(A, s, c, x) dx,
```

where `J` is the Jacobian-compensated affine Gaussian kernel. Equivalently,
the corresponding precision-scaled masses agree exactly. The proof combines
the checked fixed-matrix normalizer cancellation with
`sqrt (s*r^2) = sqrt s * |r|`; all positivity and non-singularity hypotheses
remain explicit.

Focused verification from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixJacobianCompensatedPrecisionTransport20260921.lean
```

The replay passes. `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`. This is an exact,
finite-dimensional fixed-matrix transport identity only. It does not identify
a moving matrix field, establish a nonlinear NSR-S normalizer limit, or change
R7 from `priority_unverified`.

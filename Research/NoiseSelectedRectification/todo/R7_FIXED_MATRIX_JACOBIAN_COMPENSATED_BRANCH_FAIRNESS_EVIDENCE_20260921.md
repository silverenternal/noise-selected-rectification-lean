# R7 fixed-matrix Jacobian-compensated branch fairness (2026-09-21)

`R7FixedMatrixJacobianCompensatedBranchFairness20260921.lean` registers two
exact finite-dimensional facts for Jacobian-compensated affine Gaussian
branches at one positive common precision.  Any two fixed invertible branches
have the same total mass, irrespective of their fixed matrices and centres;
therefore their literal normalized positive mass is exactly `1 / 2`:

```text
I(A+, s, c+) / (I(A+, s, c+) + I(A-, s, c-)) = 1 / 2.
```

The proof invokes the already checked compensated-normalizer identity and
keeps positive precision and both determinant-nonzero hypotheses explicit.
It does not identify NSR-S branches or allocations, allow moving matrix
fields, or establish a nonlinear/posterior or asymptotic fairness theorem.

Focused verification from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixJacobianCompensatedBranchFairness20260921.lean
```

The replay passes. `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`. R7 remains
`priority_unverified`.

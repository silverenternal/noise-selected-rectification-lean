# R7 matrix Gram-determinant Lean atom (2026-09-15)

Status: **passed, finite-dimensional matrix algebra only.** This is a new
kernel-checked predecessor for the fixed-matrix and branch-fixed-matrix
polynomial-phase calculations. It does not formalize Gaussian integration,
the determinant soft-cutoff estimates, root asymptotics, normalizer limits,
or total-variation convergence. It does not establish novelty, priority,
journal fit, or submission readiness.

## Checked source

- Source:
  `Research/NoiseSelectedRectification/R7MatrixGramDeterminantLeanAtom.lean`
- SHA-256:
  `4f4a104a9d0cf2689c031613f4cb7cb61b072faca6ccc41998b5916bb99bffa3`
- Intended Lake root, when the parent integration gate elects to register it:
  `Research.NoiseSelectedRectification.R7MatrixGramDeterminantLeanAtom`

For every finite square real matrix `A`, Lean proves

```text
det(A^T A) = det(A)^2,
sqrt(det(A^T A)) = |det(A)|.
```

If `det(A) != 0`, it additionally proves that both the Gram determinant and
the inverse absolute-determinant coefficient are strictly positive. These are
the exact finite algebra facts needed to identify the fixed-matrix factor in
the R7 reduction as `|det A|^(-1)` after forming `C = A^T A`.

The atom also proves, for a `d` by `d` scalar diagonal matrix,

```text
det(diag(c,...,c)) = c^d.
```

Thus the explicit branch regression `A_+ = 2 I_d` has determinant `2^d` at
the checked algebraic level; its inverse-determinant weight is consequently
`(2^d)^(-1)`. This closes the previously deliberately omitted determinant
calculation behind the existing abstract sign-weight calibration, but does
not itself derive a Gaussian branch mass.

## Reproduction

From the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/R7MatrixGramDeterminantLeanAtom.lean \
  -o /tmp/R7MatrixGramDeterminantLeanAtom.olean
git diff --check -- Research/NoiseSelectedRectification/R7MatrixGramDeterminantLeanAtom.lean
```

The isolated Lean check completed on 2026-09-15. The declarations report only
`propext`, `Classical.choice`, and `Quot.sound`; no project axiom or `sorry`
declaration is used.

## Scope boundary

This atom applies to finite square real matrices. It assumes neither the R7
Gaussian model nor invertibility unless positivity of an inverse determinant
is explicitly claimed. It supplies no matrix inverse factorization,
determinant monotonicity, Gaussian fibre integral, or asymptotic cutoff
argument. The fixed-matrix theorem remains a scoped conventional analytic
result subject to its existing independent-audit and integration gates.

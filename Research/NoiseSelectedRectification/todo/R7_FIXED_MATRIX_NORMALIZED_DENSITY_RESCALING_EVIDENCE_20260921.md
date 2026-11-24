# R7 fixed-matrix normalized-density rescaling evidence (2026-09-21)

Status: **kernel-checked scoped atom; not a phase-law result.**

`R7FixedMatrixNormalizedDensityRescaling20260921.lean` supplies the smallest
available fixed-matrix rescaling component of node 5 in
`R7_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md`.  It defines the literal pointwise
Jacobian-compensated density

```text
J(A,s,c,x) / commonPrecisionNormalizer(q,s)
```

and proves it has total Euclidean-volume mass one whenever `s > 0` and `A` is invertible. It also proves, for `s > 0` and `r ≠ 0`, the exact equality

```text
normalizedDensity(r • A, s, c, x) = normalizedDensity(A, s*r^2, c, x).
```

The proof composes the already checked pointwise compensated-kernel scaling
with `sqrt(s*r^2) = sqrt(s)*|r|`; the normalizer cancellation is performed in
Lean. Its unit-mass theorem independently invokes the exact compensated
normalizer identity, so “density” here is not merely nomenclature.  It is not a duplicate of the earlier unnormalised covariance, because
it establishes equality after the two distinct precision normalizations have
been divided out.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixNormalizedDensityRescaling20260921.lean
# print axioms: propext, Classical.choice, Quot.sound
```

There is no `sorryAx` or project-defined axiom in the printed dependency list.
The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.

Scope: fixed finite-dimensional real matrices, fixed centre, positive scalar
precision, and nonzero scalar rescaling.  This is only a rescaling component
for the proposed joint-density node.  It does not construct the full `(X,W)`
density in (5), prove its normalizer trichotomy or TV convergence, apply to a
polynomially varying scale or matrix field, identify an NSR-S posterior, or
establish novelty, priority, publication, or Q2 readiness.

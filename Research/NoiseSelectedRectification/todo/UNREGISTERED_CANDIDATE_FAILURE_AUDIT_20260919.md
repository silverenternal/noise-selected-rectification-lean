# Unregistered candidate failure audit (2026-09-19)

This note records exploratory files discovered during the 00→05 replay.  A
candidate is retained here only until a focused replay succeeds and the
`sorryAx` audit is clean.

## R7 Jacobian-compensated normalizer

File: `R7FixedMatrixJacobianCompensatedNormalizer20260919.lean`.

Command (repository root):

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixJacobianCompensatedNormalizer20260919.lean
```

Disposition: **repaired and passed**.  The scalar-integral and determinant
product obligations were repaired, after which the focused replay and axiom
audit passed with only standard Lean axioms.  The file is registered in
`lakefile.lean` and `scripts/NSRTrustedBoundary.lean`; its evidence and ledger
entry record only the fixed-matrix conditional scope.

## R4 normalized half-space mass

File: `R4CoalescingVoronoiGaussianNormalizedHalfspaceAtom20260919.lean`.

Command (repository root):

```text
lake env lean Research/NoiseSelectedRectification/R4CoalescingVoronoiGaussianNormalizedHalfspaceAtom20260919.lean
```

Disposition: **repaired and passed**.  The midpoint expression and
`setIntegral` scalar multiplication were repaired; focused compilation and
the axiom audit now pass with only standard Lean axioms.  The file is
registered in the Lake manifest and trusted boundary, with fixed-scale
normalization hypotheses stated explicitly in its evidence record.

These dispositions are implementation statuses only.  They neither refute
the corresponding mathematical claims nor alter the parent gate statuses.

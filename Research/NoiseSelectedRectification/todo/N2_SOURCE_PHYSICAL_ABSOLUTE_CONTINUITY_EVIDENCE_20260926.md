# N2 source/physical absolute-continuity gate — evidence (2026-09-26)

`N2SourcePhysicalAbsoluteContinuityNecessary20260926.lean` isolates the
minimal measure-theoretic condition needed by any source-null to
physical-null transport step.  For measures `μ` (source) and `ν` (physical),
the universal implication

```text
∀ s, μ s = 0 → ν s = 0
```

is definitionally equivalent to `ν ≪ μ`, proved by
`source_null_transfer_iff_physical_absolutelyContinuous`.  The companion
`not_physical_absolutelyContinuous_iff_exists_source_null_positive` gives the
exact failure witness: absence of absolute continuity is equivalent to a set
of zero source measure and nonzero physical mass.

This is a necessary interface for N2 source-to-physical nullity or COV
arguments.  It is not a Hausdorff/coarea transport theorem and does not assert
that the current NSR allocation supplies absolute continuity.  The earlier
Dirac countermodel remains the concrete witness that the premise cannot be
discarded.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2SourcePhysicalAbsoluteContinuityNecessary20260926.lean
```

passes with only `propext`, `Classical.choice`, and `Quot.sound`.

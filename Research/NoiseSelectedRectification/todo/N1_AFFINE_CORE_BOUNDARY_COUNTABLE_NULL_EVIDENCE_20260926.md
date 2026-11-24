# N1 affine countable core/boundary nullity evidence (2026-09-26)

## Kernel-checked artifact

`N1AffineCoreBoundaryCountableNull20260926.lean`

The module lifts the fixed-pair boundary-removal nullity to the full countable
pair index:

- `measure_iUnion_affineAnchoredCanonicalCrossImage_diff_core_eq_zero`: if
  every canonical child boundary remainder is null for `μ`, then the union over
  all `(row, child)` of the cross-image portions removed by safe-core
  restriction is `μ`-null, by `measure_iUnion_null` and the fixed-pair theorem.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCoreBoundaryCountableNull20260926.lean
```

Result: passed. The declaration reports only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` or project theorem axiom is used.

## Scope boundary

This is a countable measure-null handoff for discarded source components. It
does not prove the boundary remainders themselves null, candidate coverage,
local COV, H¹/2D identification, ambient tube containment, physical transport,
or a posterior limit.

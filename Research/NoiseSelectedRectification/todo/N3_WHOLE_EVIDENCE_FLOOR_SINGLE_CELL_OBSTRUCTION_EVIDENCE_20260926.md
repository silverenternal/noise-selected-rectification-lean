# N3 whole evidence floor does not imply a single-cell denominator floor (2026-09-26)

Module: `N3WholeEvidenceFloorSingleCellObstruction20260926.lean`

The theorem `whole_floor_does_not_imply_single_cell_floor` gives a two-cell
finite countermodel with nonnegative contributions `d false = 0` and
`d true = 1`.  Their aggregate satisfies the positive floor
`1 ≤ d false + d true`, while the first cell has zero denominator.  Hence a
whole-region (or finite-head aggregate) evidence floor cannot by itself yield
a positive denominator floor for an individual cell.  A cellwise positive
limit, exclusion, or mass certificate is an independent N3 caller premise.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N3WholeEvidenceFloorSingleCellObstruction20260926.lean
```

This is a logical obstruction only; it makes no claim about the actual
physical allocation or its cell limits.

# N3 cell complement decomposition evidence (2026-09-26)

`N3CellComplementDecomposition20260926.lean` proves
`compl_cell_eq_cemetery_union_cross_cells` for every literal
`PhysicalTubeAllocation`, parameter, and cell index:

```text
univ \ cell n = cemetery ∪ ⋃ m, (cell m \ cell n).
```

The result is an exact set identity.  It isolates the two terms that remain
when proving an individual allocated-cell limit: the cemetery can be handled
by the promoted Gaussian-gap envelope, while the cross-cell allocation term
must be controlled by a finite-head or exclusion argument.  Thus this atom
does not claim an individual physical-cell ratio limit and does not silently
replace the missing cross-cell transport hypothesis.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N3CellComplementDecomposition20260926.lean
```

passed; the declaration reports only `propext`, `Classical.choice`, and
`Quot.sound`.  The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.

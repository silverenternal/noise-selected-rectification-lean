# N3 cross-cell measure tail consumer evidence (2026-09-26)

## Artifact

`N3CrossCellMeasureTailConsumer20260926.lean` is registered in
`lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.

## Formal results

* `measure_compl_cell_le_gap_add_cross_tsum` derives, for every measurable
  `PhysicalTubeAllocation`,
  `μ (univ \ cell n) ≤ μ gap + ∑' m, μ (cell m \ cell n)`
  from the exact gap/cross-cell set split and outer-measure subadditivity.
* `measure_compl_cell_le_gap_add_remainder` consumes an explicit caller
  bound `crossTsum ≤ R n` and transfers it to the cell complement.
* `eventually_measure_compl_cell_lt` consumes a uniform finite gap bound
  `μ gap ≤ G`, a finite `G`, and a cross-cell remainder `R n → 0`; it proves
  eventual `μ (univ \ cell n) < G + δ`.

The last theorem is a genuine cross-cell consumer: it turns a separate
cross-cell exclusion estimate into a cell-complement estimate. It does not
construct a physical density, identify a Hausdorff/coarea image, or infer the
vanishing remainder certificate from NSR geometry.

## Verification

Focused command:

```text
lake env lean N3CrossCellMeasureTailConsumer20260926.lean
```

passes. Printed axioms are restricted to `propext`, `Classical.choice`, and
`Quot.sound`.

## Boundary

This closes only the quantitative set/measure middleware. The N3 fixed-cell
physical caller remains blocked until an actual physical cross-cell remainder
bound and allocation/image transport are supplied.

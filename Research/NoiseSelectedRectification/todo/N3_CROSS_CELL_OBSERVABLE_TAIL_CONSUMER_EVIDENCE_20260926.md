# N3 cross-cell observable tail consumer (2026-09-26)

## Kernel-checked artifact

`Research/NoiseSelectedRectification/N3CrossCellObservableTailConsumer20260926.lean`

The module imports the exact set-theoretic split and measure consumer from
`N3CellComplementGapSplit20260926` and `N3CrossCellMeasureTailConsumer20260926`.
It proves:

* `setLIntegral_compl_cell_observable_le_gap_add_remainder`: for a source
  measure `μ`, a bounded nonnegative observable `φ ≤ B` almost everywhere, and
  an explicit cross-cell estimate
  `∑' m, μ (cell m \ cell n) ≤ R n`, the selected-cell complement integral is
  bounded by `B * (G + R n)` whenever `μ gap ≤ G`;
* `eventually_setLIntegral_compl_cell_observable_lt`: if `R n → 0`, `G` and
  `B` are finite, and `B > 0`, the complement observable integral is eventually
  `< B * (G + δ)`.

The proof uses only set integral monotonicity, the exact gap/cross-cell measure
consumer, and ENNReal arithmetic. `lake env lean` reports no `sorryAx` for the
new declarations (only `propext`, `Classical.choice`, and `Quot.sound`).

## Scope and limitations

This is a source-space observable consumer. It does **not** construct a physical
cross-cell estimate, identify a cell image, prove Hausdorff/coarea transport,
or supply a common physical density/majorant. Those remain explicit caller
obligations in the N3 blocked interface.

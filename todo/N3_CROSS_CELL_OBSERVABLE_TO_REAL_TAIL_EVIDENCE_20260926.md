# N3 cross-cell observable to real tail (2026-09-26)

## Kernel-checked artifact

`Research/NoiseSelectedRectification/N3CrossCellObservableToRealTail20260926.lean`

The theorem `tendsto_toReal_compl_cell_observable_zero_of_null_gap` consumes the
source-space ENNReal observable complement estimate from
`N3CrossCellObservableTailConsumer20260926`. Under an explicit null promoted
gap, finite observable and remainder budgets, and a finite remainder budget
`R n → 0`, it proves that the real-valued `ENNReal.toReal` complement observable
tends to zero. The proof uses only ENNReal monotonicity, finite multiplication,
and squeeze at zero.

## Boundary

This is an analytic ENNReal-to-real adapter. It does not construct the physical
cross-cell estimate, identify a physical cell image, prove Hausdorff/coarea
transport, or establish a normal-coordinate limit. All such hypotheses remain
caller obligations.

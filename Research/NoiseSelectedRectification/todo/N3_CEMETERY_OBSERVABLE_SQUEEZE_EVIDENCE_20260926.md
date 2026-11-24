# N3 cemetery observable squeeze (2026-09-26)

Module: `N3CemeteryObservableSqueeze20260926.lean`

` tendsto_cemetery_zero_of_eventual_observable_domination` proves the exact
order-theoretic interface needed by finite-head BL assembly: if the cemetery
observable is eventually nonnegative and bounded above by an omitted
observable that tends to zero, then the cemetery observable tends to zero.
Physical allocation/image transport and the omitted-observable estimate remain
explicit caller hypotheses.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N3CemeteryObservableSqueeze20260926.lean
```

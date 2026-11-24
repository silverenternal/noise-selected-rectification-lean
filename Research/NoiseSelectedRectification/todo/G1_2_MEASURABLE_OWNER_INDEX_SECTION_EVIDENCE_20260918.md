# G1-2 measurable owner-index section evidence (2026-09-18)

## Scope

`G1_2MeasurableAllocationOwnerIndex20260918.lean` proves a generic first-hit
owner map for any countable measurable allocation on its allocated union.  The
map takes values in `ℕ`, so it does not assume a measurable structure on the
arbitrary stratum-label type `ι`.

`G1_2NearLevelMeasurableOwnerIndex20260918.lean` instantiates this interface
for the canonical NSR-S near-level allocation.  The allocated cells are Borel
and pairwise disjoint by the existing allocation API; consequently the
restriction of the ambient-to-index owner map is measurable and its index
fibres are exactly the allocated cells.

## Kernel evidence

```text
lake build Research.NoiseSelectedRectification.G1_2NearLevelMeasurableOwnerIndex20260918
```

succeeds.  The printed declarations use only the ordinary Lean kernel axioms
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

The generic theorems are:

- `measurable_allocationOwnerIndex`
- `allocationOwnerIndex_eq_iff_mem`
- `measurableSet_preimage_allocationOwnerIndex`

The NSR-S specialization is:

- `measurable_nearLevelMeasurableOwnerIndex`
- `nearLevelMeasurableOwnerIndex_eq_iff_mem`

## Exact limitation

This closes only the measurable map to the allocation index and the associated
Borel incidence fibres.  It does **not** provide a measurable map to `ι`, a
measurable physical-base selector inside each cell, normal-section containment,
allocated-cell/image equality, or a Hausdorff/coarea charge estimate.  Since
the current API assumes merely `[Countable ι]` and no `MeasurableSpace ι`, a
measurable stratum-label map cannot be inferred.  G1-2 therefore remains
`in_progress`.

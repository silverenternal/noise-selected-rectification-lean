# N3 single-cell ratio caller (2026-09-26)

Status: `passed_scoped; pending aggregate replay`.

`N3SingleCellRatioCaller20260926.lean` specializes
`N3CellwiseFiniteHeadRatio20260926.tendsto_ratio_of_finite_head_cellwise_limits`
to support `{n}`.  It proves the ratio limit from the explicit eventual
identities

```text
fullNum = cellNum n + cemeteryNum
fullDen = cellDen n + cemeteryDen
```

and the four corresponding cell/cemetery limits, with an explicit nonzero
limiting denominator.  It does not assert that a physical allocation has
singleton support, identify a cell image, or control omitted cross-cell tails.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N3SingleCellRatioCaller20260926.lean
```

Exit status was 0.  The exported theorem reports only `propext`,
`Classical.choice`, and `Quot.sound`.

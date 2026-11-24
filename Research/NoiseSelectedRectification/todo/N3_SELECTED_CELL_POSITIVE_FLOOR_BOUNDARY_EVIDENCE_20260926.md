# N3 selected-cell positive floor boundary (2026-09-26)

`N3SelectedCellPositiveFloorBoundary20260926.lean` checks the geometry behind
`N3ActualCellPositiveRectangleCriterion20260926`. The criterion is valid, but
its rectangle inclusion is an additional cell-specific premise. The actual
promoted cell is `U n \ ⋃ k<n, U k`, where each `U k` is a canonical open
source ball. The Lindelöf enumeration is surjective onto a countable chosen
subcover and has no irredundancy or zero-fibre incidence guarantee.

The new file establishes three exact consequences:

1. Disjointifying a repeated open ball makes its second cell empty (a
   concrete ball-cover countermodel).
2. For the literal `nearLevelCanonicalAllocatedCell`, inclusion of its source
   in any earlier source makes the cell empty. Its actual
   `selectedZeroNormalSection` is then empty too, so the established
   Hausdorff-area identity has zero on both sides and supplies no positive
   area.
3. If the actual cell has a strictly positive residual-energy gap, its
   genuine likelihood integral divided by `epsilon ^ q` tends to zero for
   every finite `q`. A separate theorem rules out any eventual positive
   lower floor under exactly this gap premise.

The file does **not** claim that a particular index in the opaque
`Classical.choose` enumeration is repeated or gapped. It proves that the
existing source-cover/COV/area specification cannot entail a positive floor
for every fixed cell. To use the positive-rectangle criterion on a specific
cell, one must establish its actual rectangle inclusion, or a weaker
positive-measure local zero-section/tube lower bound. The whole-region
evidence floor cannot replace that cell-specific fact.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N3SelectedCellPositiveFloorBoundary20260926.lean
```

It passed. All five printed theorem axioms are only `propext`,
`Classical.choice`, and `Quot.sound`; none contains `sorryAx`.

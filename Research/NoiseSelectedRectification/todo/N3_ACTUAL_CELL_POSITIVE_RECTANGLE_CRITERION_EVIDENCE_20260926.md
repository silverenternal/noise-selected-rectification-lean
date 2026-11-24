# N3 actual-cell positive rectangle criterion (2026-09-26)

`N3ActualCellPositiveRectangleCriterion20260926.lean` applies the existing
F-derived positive physical rectangle limit from
`P2ActualPhysicalRectanglePositiveLimit` to one literal
`nearLevelCanonicalAllocatedCell`. The geometric hypothesis concerns exactly
the positive radius chosen by that existing theorem, with no universal-radius
containment. It then proves an eventual strictly positive
lower bound on the cell integral divided by the actual normal-rank power of
noise. Consequently, **any established finite limit of this exact cell
integral is strictly positive**.

The assumption is a geometric subset, rather than equality of a local
rectangle and a disjointified allocation cell. The theorem does not prove
that subset or convergence of the full cell integral. Neither follows from
the existing selected-source square alone: the actual promoted cells are
differences of an arbitrary countable Lindelöf subcover. Thus this result is a
usable conditional F-side reduction, not a completed positive-limit producer
for `N3WholePromotedRegionFloorPackage20260926`.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N3ActualCellPositiveRectangleCriterion20260926.lean
```

The theorem's `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound`; there is no `sorryAx`.

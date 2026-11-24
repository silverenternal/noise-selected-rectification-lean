# N3 selected-cell interior rectangle and positive floor (2026-09-26)

`N3SelectedCellInteriorRectangle20260926.lean` supplies a real selected-cell
existence route, using the promoted allocation exactly as defined in
`P2NSRSNearLevelPhysicalAllocation`.

For any actual zero-fibre point `x`, the established near-level coverage gives
an index `n` with `x ∈ nearLevelCanonicalAllocatedCell ... n`. Because the
cell is the source `U_n` with all preceding sources removed, this is also
the first source index containing `x`. This alone gives point membership,
not interior: `x` may lie on the boundary of an earlier open source ball.

The exact sufficient F-side incidence is

```text
x ∈ U_n  and  ∀ k < n, x ∉ closure (U_k).
```

The file proves that this puts `x` in the interior of the **literal**
selected cell. Continuity of the actual Euclidean rank-selected local
inverse then provides a positive-radius physical product rectangle inside
that same cell. This radius is selected after the cell and may be smaller
than the radius chosen by `N3ActualCellPositiveRectangleCriterion20260926`.

The positive evidence floor is also proved, without assuming that the
criterion's fixed radius fits. On the smaller rectangle, the existing owned
inverse regularity and `exists_rawRectangle_integral_lower` give a positive
raw Gaussian lower bound. The genuine local Gaussian COV and the positive
linear-product Haar factor transport that bound to the physical rectangle.
Monotonicity of the nonnegative likelihood then gives an eventual positive
lower floor for the actual selected cell at `epsilon ^ data.normalRank x`.
The theorem is `exists_selectedCell_positive_floor_of_interior_stratum_point`.

Two useful corollaries are checked:

* If the first selected source `U_0` contains any clean-stratum zero point,
  actual cell `0` has a positive rank-order evidence floor; it has no
  predecessors.
* If some clean-stratum zero point satisfies the displayed source/closure
  incidence for an index `n`, there exists a literal selected promoted cell
  with such a floor.

The current opaque Lindelöf enumeration proves that every zero point belongs
to a first cell, but **does not prove** that this point avoids all preceding
source closures, or that `U_0` meets the zero fibre. Thus the new conclusion
is conditional on a precise property of the actual allocation, not on an
abstract replacement cover. A boundary-touching predecessor is the remaining
geometric obstruction to this interior-rectangle argument; other approaches
could use one-sided tubes or positive section measure instead.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N3SelectedCellInteriorRectangle20260926.lean
```

It passed. All six printed theorem axioms are only `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

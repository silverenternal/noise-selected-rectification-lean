# N1 affine all-index positive-square obstruction evidence (2026-09-24)

**Status:** passed exact obstruction plus minimal measurable/disjoint family
middleware; not registered by this worker.

Module:
`N1AffineAllIndexPositiveSquareObstruction20260924.lean`.

The checked declarations prove:

- every positive-radius literal affine square contains its physical centre;
- the two distinct encoded indices `Nat.pair i 0` and `Nat.pair i 1` in the
  child-boundary-refined allocation have the same centre;
- consequently no everywhere-positive radius function makes the copied
  all-index square family pairwise disjoint;
- ordered disjointification produces measurable pairwise-disjoint ambient
  subsets of the literal squares;
- exact cross-image clipping produces measurable pairwise-disjoint same-index
  trace cells, each contained in the literal zero fibre.

Focused replay:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineAllIndexPositiveSquareObstruction20260924.lean
```

completed successfully.  Every printed declaration uses only the standard
trusted axioms `propext`, `Classical.choice`, and `Quot.sound`; there is no
`sorryAx`.

The result retires direct all-index copying of the `(0,0)` positive square.
It does not retire a disjointified physical family whose local COV and
same-index area certificates are proved after restriction.  It also supplies
no uniform finite normal constant; the current selected-witness constant has
no proved translation-naturality or all-index supremum bound.

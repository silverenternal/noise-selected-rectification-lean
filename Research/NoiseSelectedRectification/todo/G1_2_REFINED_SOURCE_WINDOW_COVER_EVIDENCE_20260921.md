# G1-2 refined source/window cover: topological atom (2026-09-21)

## Registered statement

`G1_2RefinedSourceWindowCover20260921.lean` introduces
`refinedSourceWindowNeighborhood`: at every literal zero-fibre centre it
intersects the already derived reciprocal-grid canonical COV source with a
separately supplied ambient common-window neighbourhood.

Under the explicit hypotheses

```text
IsOpen (commonWindow x)
(x : NSRSAmbient d) ∈ commonWindow x
```

for every `x : zeroFibre`, it kernel-checks:

1. the refined set is open and contains its centre;
2. there is `r > 0` with
   `ball x r ⊆ reciprocalGridCOVSource x ∩ commonWindow x`;
3. Lindelöf extracts a countable centre set whose refined family covers the
   literal `zeroFibre`.

Thus the countability/coverage half of the replacement route no longer needs
a new selection principle once the local ambient-window input is available.

## Exact remaining geometric input

The current fixed-source API
`exists_owned_common_euclidean_topological_zeroSlice_window` yields a compact
closed ball in **Euclidean product-coordinate target space** and slice/chart
agreement there.  It does not yield a set
`commonWindow x : Set (NSRSAmbient d)` that is open in the ambient topology,
contains `x`, and whose zero-fibre points admit the frozen-normal
reconstruction.  In particular, the checked API has no theorem turning that
coordinate closed ball into an ambient open neighbourhood contained in the
actual-slice common-window image.

This module therefore does not conceal that implication as a premise of an
allocation/image theorem.  It also proves no image equality, Borel tangent
pullback, area formula, disjointification, or posterior assertion.

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G1_2RefinedSourceWindowCover20260921.lean
```

The printed axiom closures of both exported theorems list only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

G1-2 and G2-1 remain `in_progress`.

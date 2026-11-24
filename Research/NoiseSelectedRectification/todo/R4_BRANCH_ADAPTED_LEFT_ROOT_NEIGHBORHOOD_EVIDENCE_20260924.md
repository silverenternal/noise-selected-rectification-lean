# R4 left-root neighbourhood lower-bound evidence

Date: 2026-09-24

Focused and registered replays:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedLeftRootNeighborhoodAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedLeftRootNeighborhoodAtom20260924
```

Both pass after registration.  The printed axiom closure of the geometry,
scale identity, phase bound, kernel floor, and positive-window-measure facts
is only `propext`, `Classical.choice`, and `Quot.sound`.

The result is the left-root pointwise/measure atom.  A later declaration must
still prove the actual restricted integral lower bound before it can be used
as a normalizer lower term for display (13).

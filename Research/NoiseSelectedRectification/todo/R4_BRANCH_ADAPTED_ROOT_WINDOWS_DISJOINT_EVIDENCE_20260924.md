# R4 disjoint shrinking root windows evidence

Date: 2026-09-24

Focused and registered replays:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedRootWindowsDisjointAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedRootWindowsDisjointAtom20260924
```

Both commands pass after registration.  The printed axiom closure of every
new radius and set-geometry declaration is only `propext`, `Classical.choice`,
and `Quot.sound`.

The evidence covers the strict radius budget and literal disjointness of the
two existing closed windows.  It contains no integral or `H` lower-bound
combination.

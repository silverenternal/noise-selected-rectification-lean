# R4 right-root neighbourhood lower-bound evidence

Date: 2026-09-24

Focused and registered replays:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedRightRootNeighborhoodAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedRightRootNeighborhoodAtom20260924
```

Both pass after registration.  The printed axiom closure of the radius,
geometry, scale, phase, kernel-floor, and positive-window-measure facts is
only `propext`, `Classical.choice`, and `Quot.sound`.

The result is limited to the independently formalized right-root
pointwise/measure atom centred at `L`.  It asserts no restricted kernel
integral lower bound, total normalizer lower bound, left/right combination,
or display-(13) assembly.

# R4 right-root restricted-integral evidence

Date: 2026-09-24

Focused and registered replays:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedRightRootRestrictedIntegralAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedRightRootRestrictedIntegralAtom20260924
```

Both pass after registration.  The build completes with 8,659 jobs.  The
printed axiom closures for the exact constant integral, the restricted lower
bound, and strict positivity contain only `propext`, `Classical.choice`, and
`Quot.sound`.

The verified scope is the right-root restricted integral alone.  In
particular, this evidence does not certify a combined two-window or global
normalizer lower bound, display (13), display (14), or any probability-law
claim.

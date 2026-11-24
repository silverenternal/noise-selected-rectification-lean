# R4 left-halfline indicator transport evidence

Date: 2026-09-24

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedLeftHalflineIndicatorTransportAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedLeftHalflineIndicatorTransportAtom20260924
```

The focused compilation and registered target build pass.  All five printed
theorem closures contain only `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorryAx`.  The registered build completed at 8,661 jobs.

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  This evidence establishes the one-sided
actual left-halfline integral upper bound, but does not evaluate its
transformed-profile integral, combine branches, or establish display (13).

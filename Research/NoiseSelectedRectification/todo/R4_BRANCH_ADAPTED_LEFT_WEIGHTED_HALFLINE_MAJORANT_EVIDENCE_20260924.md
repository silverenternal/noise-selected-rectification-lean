# R4 display-(13) left weighted-halfline majorant evidence

Date: 2026-09-24

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924
```

Both commands pass.  The two printed declaration closures contain only
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.
The registered target build completed at 8,661 jobs.

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  This evidence is limited to its two
pointwise weighted majorants and does not establish any integral or global
contact-moment bound.

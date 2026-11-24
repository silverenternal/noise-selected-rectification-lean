# R4 display-(13) right-halfline weighted-majorant evidence

Date: 2026-09-24

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedRightHalflineWeightedMajorantAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedRightHalflineWeightedMajorantAtom20260924
```

Both commands pass.  The printed axiom closure of both declarations is limited
to `propext`, `Classical.choice`, and `Quot.sound`.

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  This evidence covers only the pointwise
weighted right-halfline atom; it supplies no integral or global moment bound.

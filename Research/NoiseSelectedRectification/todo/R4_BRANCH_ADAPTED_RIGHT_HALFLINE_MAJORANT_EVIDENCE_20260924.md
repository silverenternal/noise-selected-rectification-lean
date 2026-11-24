# R4 branch-adapted right-halfline majorant evidence

Date: 2026-09-24

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedRightHalflineMajorantAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedRightHalflineMajorantAtom20260924
```

The focused Lean replay passes. The printed axiom closure of both declarations
is limited to `propext`, `Classical.choice`, and `Quot.sound`.

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`. This evidence records only the
right-halfline pointwise atom; no measure substitution, Jacobian,
restricted-integral estimate, lower mass, display (13), or display (14) is
claimed.

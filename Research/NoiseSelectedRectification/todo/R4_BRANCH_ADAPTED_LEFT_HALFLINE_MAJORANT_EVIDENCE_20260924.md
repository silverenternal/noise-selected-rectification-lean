# R4 branch-adapted left-halfline majorant evidence

Date: 2026-09-24

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedLeftHalflineMajorantAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedLeftHalflineMajorantAtom20260924
```

The focused Lean replay passes. The printed axiom closure of all four
declarations is limited to `propext`, `Classical.choice`, and `Quot.sound`.

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`. This evidence records only the left
pointwise majorant atom; it does not claim a measure transform, Jacobian,
left-halfline integral, matching right-halfline estimate, lower normalizer
term, display (13), or display (14).

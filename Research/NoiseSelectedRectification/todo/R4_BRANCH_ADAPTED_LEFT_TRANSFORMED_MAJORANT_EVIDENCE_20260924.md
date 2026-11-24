# R4 left transformed-majorant evidence

Date: 2026-09-24

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedLeftTransformedMajorantAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedLeftTransformedMajorantAtom20260924
```

The focused Lean check passes.  The printed closures for the scaled identity
and `Ioi` integrability contain only `propext`, `Classical.choice`, and
`Quot.sound`.  The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`; its registered build passes (8,660 jobs).

This evidence is limited to the fixed transformed profile on `Ioi 0` and the
pointwise scale cancellation.  It does not verify a transformed original
kernel integral, any whole-line or left-halfline bound, lower normalizer mass,
or display (13).

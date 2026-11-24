# R4 branch-adapted right-halfline integral evidence

Date: 2026-09-24

Focused validation passed:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedRightHalflineIntegralAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedRightHalflineIntegralAtom20260924
```

The public declarations print an axiom closure limited to `propext`,
`Classical.choice`, and `Quot.sound`.  The module is registered in
`lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.

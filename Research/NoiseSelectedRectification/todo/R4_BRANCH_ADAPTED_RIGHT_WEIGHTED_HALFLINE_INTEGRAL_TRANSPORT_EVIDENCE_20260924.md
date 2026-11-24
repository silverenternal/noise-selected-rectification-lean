# R4 right weighted-halfline integral transport evidence

Date: 2026-09-24

Focused and registered replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedRightWeightedHalflineIntegralTransportAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedRightWeightedHalflineIntegralTransportAtom20260924
./scripts/check_nsr_trusted_boundary.sh
```

All commands pass.  Both printed theorem closures contain only `propext`,
`Classical.choice`, and `Quot.sound`; neither contains `sorryAx` or a custom
axiom.  The module is registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.  This evidence covers only the stated
right-side restricted-measure declarations.

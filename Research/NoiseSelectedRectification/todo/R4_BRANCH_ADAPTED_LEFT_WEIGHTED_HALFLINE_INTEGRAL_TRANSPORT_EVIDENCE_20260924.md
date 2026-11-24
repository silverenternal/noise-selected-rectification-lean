# R4 left weighted-halfline integral transport evidence

Date: 2026-09-24

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedLeftWeightedHalflineIntegralTransportAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedLeftWeightedHalflineIntegralTransportAtom20260924
./scripts/check_nsr_trusted_boundary.sh
```

The focused Lean check, registered target build, and trusted-boundary audit
pass. Both printed theorem closures contain only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` or custom axiom occurs.
The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`. This evidence covers only the stated
left-side restricted-measure declarations.

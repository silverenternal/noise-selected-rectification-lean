# R4 weighted scale algebra evidence

Date: 2026-09-24

Registered replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedWeightedScaleAlgebraAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedWeightedScaleAlgebraAtom20260924
bash scripts/check_nsr_trusted_boundary.sh
```

The module is listed in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.  Its three `#print axioms` reports must
contain only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or
custom axiom is accepted. The focused Lean check, registered target build,
and trusted-boundary audit pass. This evidence is limited to the stated scalar
identities.

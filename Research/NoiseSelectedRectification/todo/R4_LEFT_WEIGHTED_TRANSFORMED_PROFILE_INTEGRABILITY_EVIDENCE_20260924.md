# R4 left weighted transformed-profile integrability evidence

Date: 2026-09-24

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedLeftWeightedTransformedProfileIntegrabilityAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedLeftWeightedTransformedProfileIntegrabilityAtom20260924
./scripts/check_nsr_trusted_boundary.sh
```

The focused Lean check and the registered target build pass; the target build
completed at exactly 8,662 jobs.  The theorem's
printed closure contains only `propext`, `Classical.choice`, and `Quot.sound`.
The registered trusted-boundary audit passes without `sorryAx` or a custom
axiom.  This evidence concerns the one declaration and its stated restricted
measure only.

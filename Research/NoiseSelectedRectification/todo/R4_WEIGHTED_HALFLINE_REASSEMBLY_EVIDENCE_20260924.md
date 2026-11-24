# R4 weighted-halfline reassembly evidence

Date: 2026-09-24

Registered replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4WeightedHalflineReassembly20260924.lean
lake build Research.NoiseSelectedRectification.R4WeightedHalflineReassembly20260924
./scripts/check_nsr_trusted_boundary.sh
```

The focused Lean check, registered target build, and trusted-boundary audit
pass.  The four printed closures contain only `propext`, `Classical.choice`,
and `Quot.sound`; no closure contains `sorryAx` or a custom axiom.  The module
is listed in `lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.

This evidence certifies only the conditional exact partition theorem.  In
particular, its `Integrable f volume` premise is neither discharged nor
weakened by this module.

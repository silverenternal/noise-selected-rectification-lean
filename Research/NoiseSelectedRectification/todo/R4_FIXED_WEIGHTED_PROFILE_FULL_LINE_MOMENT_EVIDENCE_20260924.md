# R4 fixed weighted-profile full-line moment evidence

Date: 2026-09-24

Registered replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedFixedWeightedProfileFullLineMoment20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedFixedWeightedProfileFullLineMoment20260924
bash scripts/check_nsr_trusted_boundary.sh
```

The focused check, registered target build, and trusted-boundary audit pass.
All six printed theorem closures contain only `propext`, `Classical.choice`,
and `Quot.sound`; no closure contains `sorryAx` or a custom axiom.  The module
is listed in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.

This evidence is confined to the fixed-profile finite-mass and
restriction-monotonicity interfaces stated in the semantic audit.

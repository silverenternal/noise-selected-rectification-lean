# R4 weighted numerator envelope evidence

Date: 2026-09-24

The registered module is
`R4WeightedNumeratorEnvelope20260924.lean`. Its public theorem is
`integral_nearestContact_rpow_mul_h_le_weightedProfileEnvelope`.

Validation commands:

```sh
lake env lean Research/NoiseSelectedRectification/R4WeightedNumeratorEnvelope20260924.lean
lake build Research.NoiseSelectedRectification.R4WeightedNumeratorEnvelope20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

The module is listed in `lakefile.lean` and imported from
`scripts/NSRTrustedBoundary.lean`. Its printed theorem closure must contain
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or custom
axiom is accepted. This evidence concerns the scoped numerator envelope only.

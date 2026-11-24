# G3 global weak PDE blocker audit

`ConditionalVelocityIdentification.lean` contains one theorem,
`observation_candidate_ae_eq_conditionalVelocity_of_preimage_calibration`.
It proves an a.e. equality only under the explicit preimage-calibration
hypothesis; it does not construct a time-dependent posterior curve, establish
weak time derivatives, or identify a limiting source term.

Reproduction from the Lake root:

```text
lake env lean Research/NoiseSelectedRectification/ConditionalVelocityIdentification.lean
```

Exit status 0; the theorem uses only `propext`, `Classical.choice`, and
`Quot.sound`. The missing global curve/weak-derivative hypotheses are semantic,
not build failures, so G3 remains blocked.

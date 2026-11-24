# Periodic canonical transport/owner-charge bridge (2026-09-27)

**State: passed conditionally on the original canonical nonescape certificate.**

`N2PeriodicCanonicalTailTransportOwnerChargeBridge20260927.lean` composes two
independently verified N2 atoms on the same literal least-grid allocation.  If
`HasCanonicalNearLevelNonescape` holds (and the zero fibre is nonempty), then:

* the tail transport certificate yields one common positive radius containing
  the full periodic sheet strip and every isolated integer-grid root ball in
  the canonical physical region;
* for every `eta > 0`, a finite allocated-cell head has selected likelihood
  tail divided by `epsilon` eventually below `eta` as `epsilon -> 0+`.

The bridge introduces no replacement atlas, source equivariance, or phase-band
coverage premise.  It therefore does not upgrade the conditional nonescape
statement to an unconditional theorem.

Verification: `lake env lean Research/NoiseSelectedRectification/N2PeriodicCanonicalTailTransportOwnerChargeBridge20260927.lean`
passes.  The declaration reports only `propext`, `Classical.choice`, and
`Quot.sound`.

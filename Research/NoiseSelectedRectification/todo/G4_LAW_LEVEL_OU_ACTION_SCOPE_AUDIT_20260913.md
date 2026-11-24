# G4 law-level OU action scope audit

Replayed from Lake root:
`lake env lean Research/NoiseSelectedRectification/LawBasedOUEnergy.lean`
(exit 0). The module prints axioms for its finite-action and conditional-
expectation declarations; all are exactly `propext`, `Classical.choice`, and
`Quot.sound`, with no `sorryAx`.

The strongest checked declaration is
`conditionalVelocity_action_le_uniform_budget`: it bounds fixed-parameter
conditional velocity action in the explicit Gaussian coupling. Its quantifiers
contain fixed `(κ,c,t)` and do not produce joint time-state regularity, a
zero-refresh quotient, RLF flow, or endpoint limit. Thus it supports G4 only and
cannot close the blocked G4-1 row.

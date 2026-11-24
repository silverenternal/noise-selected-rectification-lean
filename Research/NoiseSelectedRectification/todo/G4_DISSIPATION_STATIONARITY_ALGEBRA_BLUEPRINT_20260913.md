# G4 dissipation/stationarity algebra atom blueprint (2026-09-13)

## Scope

Isolate the scalar algebra used after an analytic OU/rectification energy
identity has been established.  The atom assumes a nonnegative dissipation
quantity `D` and the identity `E' = -2 D`; it proves monotonicity and the
stationary implication `E' = 0 -> D = 0`.  It does not construct the energy
identity, identify an OU generator, or prove global stationarity.

## Verification

Implement `G4DissipationStationarityAlgebra.lean`, run a focused `lake env
lean` check, and inspect `#print axioms`.  Register as supporting evidence
only; G4-1 remains blocked.

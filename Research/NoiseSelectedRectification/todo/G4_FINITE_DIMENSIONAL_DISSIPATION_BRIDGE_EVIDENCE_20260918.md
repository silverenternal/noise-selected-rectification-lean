# G4 finite-dimensional dissipation bridge evidence (2026-09-18)

`G4FiniteDimensionalDissipationBridge.lean` proves the finite-dimensional conditional implication from an exact quadratic dissipation identity and stationarity to `A v = 0`, plus the explicit invariant-domain certificate. This does not derive the identity, domain/graph closure, or source identification for NSR-S; G4-1 remains `blocked`.

Verification: `lake env lean Research/NoiseSelectedRectification/G4FiniteDimensionalDissipationBridge.lean` (no `sorryAx`; standard kernel axioms only).

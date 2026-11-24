# G4 dissipation/stationarity algebra evidence

Status: **supporting Lean atom passed; G4-1 remains blocked.**

`G4DissipationStationarityAlgebra.lean` was replayed from the repository
root with:

```text
lake env lean Research/NoiseSelectedRectification/G4DissipationStationarityAlgebra.lean
```

The three declarations
`energy_derivative_nonpositive`, `dissipation_eq_zero_of_stationary`, and
`stationary_dissipation_certificate` compile and print only `propext`,
`Classical.choice`, and `Quot.sound`. The historical check log that reported
an unknown `Mathlib` prefix came from a non-Lake invocation and is not a
valid verification result.

The atom is registered as a Lake root, trusted-boundary import, required
module, and required declaration. It proves only scalar consequences of the
explicit premises `E'=-2D`, `D>=0`, and `E'=0`. It neither derives that
energy identity from the NSR-S/OU dynamics nor supplies an operator domain,
closure, solution theory, or Brenier-selection result. Thus G4-1 remains
`blocked`.

# G4 asymptotic dissipation graph atom (2026-09-19)

`G4AsymptoticDissipationGraph20260919.lean` proves a filter-level
strengthening of the G4 closure bridge. For a continuous linear operator `A`
and `uᵢ → u`, the exact identity `E'ᵢ = -2 ‖A(uᵢ)‖²` together with
`E'ᵢ → 0` implies `A u = 0`. The proof derives norm convergence by an
order-topology squeeze and then uses closedness of the operator graph.

The atom remains conditional on the NSR-S energy identity, energy convergence,
and a common continuous/operator-closed realization. It does not identify the
NSR-S operator or establish the weak PDE/source limit; G4-1 remains blocked.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/G4AsymptoticDissipationGraph20260919.lean
```

The kernel report has no `sorryAx` (only standard Lean foundation axioms).

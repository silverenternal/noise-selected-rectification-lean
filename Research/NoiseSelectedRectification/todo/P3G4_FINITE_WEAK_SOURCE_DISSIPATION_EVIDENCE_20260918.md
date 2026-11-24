# G3-2/G4-1 finite weak-source to dissipation bridge (2026-09-18)

`P3G4FiniteWeakSourceDissipation.lean` composes the trusted conditional
dominated weak-source limit with the finite-dimensional operator dissipation
interface.  For a countably generated nontrivial filter, it assumes:

1. eventual strong measurability, one integrable noise-independent majorant,
   a.e. source convergence, and nonzero evidence limit (the G3 DCT/division
   hypotheses);
2. the normalized weak source is eventually the energy derivative
   `-2 * ‖A (v n)‖^2`;
3. `v n → v_lim` and `A` is a continuous linear operator.

If the limiting weak source integral is zero, the theorem proves
`A v_lim = 0`.  The proof uses only dominated convergence, continuity of the
operator, uniqueness of limits, and norm algebra.  It has no `sorryAx` (the
kernel report contains only `propext`, `Classical.choice`, and `Quot.sound`).

This is a conditional interface, not a G3/G4 closure: current NSR-S work does
not supply the noise-independent majorant, source limit, energy identity, or
operator-domain/PDE transport needed to instantiate it.  Therefore G3-2 and
G4-1 remain respectively `blocked` in the execution ledger.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P3G4FiniteWeakSourceDissipation.lean
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
```

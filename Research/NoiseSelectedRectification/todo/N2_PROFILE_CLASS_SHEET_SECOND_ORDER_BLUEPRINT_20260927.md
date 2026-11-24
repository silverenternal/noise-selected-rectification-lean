# Profile-class sheet second-order blueprint

For any `PeriodicSimpleRootProfile`, the physical sheet change of variables
`y=εu` gives the rescaled kernel `K_g(ε,s,u)`. Its zero-noise density is
`K_g(0,s,u)`, and the exact ratio is

`K_g(ε,s,u)/K_g(0,s,u) = exp(εu³ − ε²(u²+u⁴)/2)`.

The first variation is `K_g(0,s,u)u³`. It is odd in `u`, while the remaining
factors are even. Consequently its full-space integral vanishes. The moving
sheet window contributes a tail quotient bounded by `2|u|` times the Gaussian
envelope. On the window, the exponential difference inequality and the
profile-independent bound `K_g(ε,s,u), K_g(0,s,u) ≤ exp(−s²/2)exp(−u²/8)`
give an integrable polynomial-Gaussian envelope for the difference quotient.
Dominated convergence yields `∫ density_g ε = ∫ K_g(0) + o(ε)`, and the
physical Jacobian ε upgrades this to a sheet mass remainder `o(ε²)`.

This is a statement about the explicit physical sheet tube. It neither
identifies a canonical selected allocation nor supplies the isolated branch
aggregate. Instantiate sine and sine-plus-cubic-sine only after the general
lemma compiles; keep the class-level and model-specific names separate.

## Proof status (2026-09-27)

`N2ProfileClassSheetSecondOrder20260927.lean` proves the full quotient DCT,
physical change of variables, and `o(ε²)` for the **open** sheet strip
`|y|<1/2` and every `PeriodicSimpleRootProfile`. The profile-class theorem
and sine witness instance passed focused `lake build` (8,800 jobs). An
explicit wrapper records the independently proved sine-plus-cubic-sine
**closed** strip result from `N2PeriodicPerturbedSheetSecondOrder20260927.lean`;
it does not assert a currently unavailable class witness for that profile.
All printed axiom sets are `[propext, Classical.choice, Quot.sound]`.

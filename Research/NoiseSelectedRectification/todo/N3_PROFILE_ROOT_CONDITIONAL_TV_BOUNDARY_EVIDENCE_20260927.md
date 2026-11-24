# N3 root-union conditional law: physical total variation

`N3ProfileRootConditionalTVBoundary20260927.lean` constructs the true
normalized full-plane profile posterior conditioned on the **same literal
physical root-box union** used in the existing rare-event and atomic-BL
results. It also constructs the corresponding physical atomic probability
measure with the previously proved weights `rootAtomicWeight = a_i/A_g`.

For every `ρ>0` and real `ε` (hence every positive noise), the true posterior
gives the open root union positive mass, so its conditional measure is a
probability. That measure is absolutely continuous with respect to planar
volume and assigns the line `y=1` mass zero; the atomic law assigns that
line mass one. The two measures are mutually singular. Lean proves their
signed difference has **full variation mass exactly 2**, hence probability
TV (half variation) exactly **1**. The existing conditional unit-BL limit
and discrete label `ℓ¹` convergence therefore do not imply physical TV
convergence; the paper now states this topology boundary explicitly.

Focused `lake env lean Research/NoiseSelectedRectification/N3ProfileRootConditionalTVBoundary20260927.lean`
passed without warnings. Four printed theorem axiom sets contain only
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx` or
project axiom. This is a profile-class physical-allocation result, not a
canonical selected-cell or generic NSR-S theorem. Full integration results
are recorded in `todo/05_execution_ledger.md` after registration.

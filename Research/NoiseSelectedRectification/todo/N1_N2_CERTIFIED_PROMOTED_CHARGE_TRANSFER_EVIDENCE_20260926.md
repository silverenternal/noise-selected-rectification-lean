# N1/N2 exact-fibre common charge refinement (2026-09-26)

`N1N2CertifiedPromotedChargeTransfer20260926.lean` intersects each N1
certified ambient cell's exact-zero-fibre trace with each actual N2 promoted
ambient cell. These common base cells form a countable disjoint refinement of
every N1 exact-fibre cell because the N2 promoted region covers the zero
fibre. A nonempty intersection has the same literal stratum owner on both
sides. The intrinsic `G_q` charge of each intersection is bounded by its N2
slice charge, and each N1 allocated `G_q` charge equals the tsum over its N2
intersections. The module also rewrites an existing N1 finite-noise bound over
this exact common refinement, retaining the N1 centre factor on its parent.

These are F-side theorems, not an ambient finite-noise transport theorem.
`certifiedFiniteNoiseMass` is a scalar normal/tangent integral associated with
the N1 allocation. The common base intersections do not identify its normal
tube with the N2 promoted ambient posterior cells. A pointwise incidence/COV
or quantitative charge-transfer bound on the actual N2 cells is still needed.
The theorem deliberately avoids equating disjointified ambient cells from
matching zero-fibre traces, which the separate Lean countermodel refutes.

Focused `lake env lean
Research/NoiseSelectedRectification/N1N2CertifiedPromotedChargeTransfer20260926.lean`
passes. Its five printed theorem dependencies contain only `propext`,
`Classical.choice`, and `Quot.sound`.

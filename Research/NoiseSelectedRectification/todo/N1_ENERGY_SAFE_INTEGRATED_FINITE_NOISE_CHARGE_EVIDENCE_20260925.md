# N1 energy-safe integrated finite-noise charge evidence (2026-09-25)

Scope is active second-stage N1/G2 only; preceding-stage work counts zero.

`N1EnergySafeIntegratedFiniteNoiseCharge20260925.lean` integrates the
energy-safe pointwise finite-noise estimate over the full normal coordinate.
The resulting ENNReal bound is the explicit energy-safe factor times the
literal zero-slice principal-charge integrand and contains `exp 2` rather than
an exponentially growing centre-energy term.

`finiteNoiseCellMass_le_mul_energySafePrincipalCharge` then integrates over
the same literal measurable tangent cell. Any finite bound for the displayed
energy-safe factor yields exactly that constant times the matching principal
charge, using the retained physical energy-safe geometry.

The remaining factor still contains the current derivative/Cramer powers.
This module neither declares those uniformly bounded nor claims the original
unweighted `G_q` budget absorbs them.

Focused verification passes. Both printed theorems depend only on `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

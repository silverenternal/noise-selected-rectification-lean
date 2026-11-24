# N3 singleton bounded-Lipschitz assembly evidence (2026-09-26)

Module: `N3SingletonBLAssembly20260926.lean`

The theorem
`VPSP.N3SingletonBLAssembly20260926.boundedLipschitzConverges_of_eventual_singleton_support`
proves the explicit singleton BL endpoint.  Under eventual support on one
allocation cell, it applies the pushed-observable ratio theorem independently
to every unit bounded-Lipschitz test and identifies the resulting quotient with
a caller-supplied candidate limit law.  The cell and cemetery numerator
limits, the two denominator limits, the nonzero limiting denominator, support
identity, and the final limit-law integral identity are all explicit premises.

This is analytic singleton middleware only.  It does not prove physical
transport, allocation-image identification, cellwise limits, or a generic
cross-cell tail estimate.  It is registered in `lakefile.lean` and checked by
`lake env lean Research/NoiseSelectedRectification/N3SingletonBLAssembly20260926.lean`.

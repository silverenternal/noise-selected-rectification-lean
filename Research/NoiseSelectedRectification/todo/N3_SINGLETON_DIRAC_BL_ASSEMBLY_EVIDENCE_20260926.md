# N3 singleton Dirac bounded-Lipschitz caller evidence (2026-09-26)

Module: `N3SingletonDiracBLAssembly20260926.lean`

The theorem
`VPSP.N3SingletonDiracBLAssembly20260926.boundedLipschitzConverges_of_eventual_singleton_support_dirac`
instantiates the singleton bounded-Lipschitz endpoint with the explicit candidate
law `Measure.dirac x`.  It retains the eventual singleton support, four
cell/cemetery numerator and mass limits, nonzero denominator, and the scalar
caller identity
`(cellNumLimit test + cemeteryNumLimit test) /
 (cellMassLimit + cemeteryMassLimit) = test x`
for every unit bounded-Lipschitz test.  The only additional step proved by the
module is the Dirac evaluation identity via `integral_dirac'`; no physical
transport, cellwise limits, generic tails, or ratio identity is inferred.

Verification: `lake env lean Research/NoiseSelectedRectification/N3SingletonDiracBLAssembly20260926.lean`.
The focused build reports only standard foundational axioms (`propext`,
`Classical.choice`, `Quot.sound`) and no `sorryAx`.

# Same-allocation coefficients for the independent affine zero cover

The independent `affineZeroCoverCell` is the exact physical inverse image of
`P2NSRSGlobalPhysicalCover.globalCanonicalAllocatedCell`, not of the
near-level promoted allocation. Each parent is literally a Euclidean ball
centred at one selected zero-fibre point with its least valid reciprocal-grid
radius. Use this ball provenance and `N2AffineBallDisjointificationTrace` to
prove its normal-ray indicator has an a.e. zero-section trace.

For a fixed original zero-cover cell, use the generic arbitrary-measurable-
ambient-cell likelihood-to-common-Lebesgue identity from
`N2AffineCertifiedCellActualLimit`, normal rescaling, the generic a.e.-trace
DCT, and the existing factorization of the zero-trace integral. The limit
coefficient is the standard tangent Gaussian mass of the cell's exact
zero-normal section; the universal normal Gaussian factor equals one.

The selected cells are Borel and disjoint, and their union covers the full
zero fibre. Therefore the tangent Gaussian masses of their zero sections
have `HasSum` one. Combine this with the full affine evidence coefficient
one and fixed-cell limits using `N2MassConservationFiniteHeadTail`; the
previous no-`hnonescape` Gaussian finite-head tail supplies an independent
check of no index escape. For the limiting mixture, use these same cell
sections and the existing full affine posterior BL law. Any conditional cell
law or mixture identity must refer to the zero-cover family throughout.

Blueprint written before Lean. Completed in
`N2AffineZeroCoverCoefficient20260927.lean` and
`N2AffineZeroCoverLimitMixture20260927.lean`. Focused `lake env lean`
passes for both files. All printed theorems have only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`.

The original `globalCanonicalAllocatedCell` source is definitionally a
least-index disjointification of actual Euclidean balls. Its a.e. normal-ray
trace follows from the finite zero-line frontier theorem. Generic actual-
cell COV, normal rescaling, and DCT prove each real likelihood/epsilon limit
is `zeroCoverCoefficient n`, exactly the Gaussian mass of that cell's own
zero-normal section. These masses have `HasSum` one. The full affine evidence
also has coefficient one, so the generic mass-conservation theorem gives an
absolute finite-head error bound on this same allocation.

The tangent mixture is the sum of standard Gaussian measures restricted to
those exact zero sections. Its pushforward by the physical horizontal
embedding is the sum of the corresponding ambient subprobability
components, and equals the already proved full affine zero-fibre Gaussian
law. The genuine affine posterior therefore converges in unit-BL sense to
this named same-allocation mixture. This is independent of, and does not
identify with, the `nearLevelCanonicalAllocatedCell` family.

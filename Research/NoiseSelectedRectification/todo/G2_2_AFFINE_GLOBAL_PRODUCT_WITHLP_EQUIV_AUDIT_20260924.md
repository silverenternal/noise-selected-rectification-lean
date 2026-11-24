# G2-2 affine global product `WithLp` equivalence audit

The existing `planeToPairLinear` is continuous linear and is bijective using
`planeToPair`/`pairToPlane`. `ContinuousLinearEquiv.ofBijective`, coordinate
swap, and `WithLp.prodContinuousLinearEquiv` therefore produce the required
typed equivalence. The exact output is `(v,s)`, matching the existing global
product coordinate.

This proves only a concrete affine coordinate middleware. The global-chart
obstruction remains: this equivalence does not identify the independently
selected strict-IFT chart or its live density.

# N3 normal-coordinate ratio middleware evidence (2026-09-26)

## Formal artifact

`P2N3NormalCoordinateRatioMiddleware20260926.lean` proves
`VPSP.P2N3NormalCoordinateRatioMiddleware20260926.tendsto_product_profile_ratio`.

Given a common normal kernel and two clean product-chart densities, the existing
`cleanProductProfile_localizes` DCT theorem supplies numerator and denominator
limits.  The new theorem composes those limits with `Tendsto.div`, retaining an
explicit nonzero denominator condition.  The result is a fixed normal-coordinate
product-profile ratio limit at `𝓝[>] 0`.

## Verification

- `lake env lean Research/NoiseSelectedRectification/P2N3NormalCoordinateRatioMiddleware20260926.lean` passes.
- The declaration reports only the project trusted axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- The module is registered in `lakefile.lean` and imported by
  `scripts/NSRTrustedBoundary.lean`.

## Scope and remaining obligations

This is an analytic chart-coordinate middleware.  It does not identify a
physical NSR allocation cell with the product chart, prove chart Jacobian
transport, or estimate the physical off-cell remainder.  Those facts remain
explicit caller hypotheses in the N2/N3 interfaces; consequently this artifact
does not close `N3_FIXED_CELL_PHYSICAL_CALLER` or the final global posterior
assembly.

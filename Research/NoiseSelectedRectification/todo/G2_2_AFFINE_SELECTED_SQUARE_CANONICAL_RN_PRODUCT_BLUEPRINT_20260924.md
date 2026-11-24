# G2-2 affine selected-square canonical RN/product blueprint (2026-09-24)

## Exact local goal

For the literal common selected/canonical local square already constructed at a
fixed affine-sheet centre, prove that its actual derivative-coordinate source
is measurable and that the frozen derivative, with its explicit inverse-Haar
Radon--Nikodym density, pushes that *restricted* source measure to the
normal×tangent product measure restricted to the square's own
`canonicalOwnedCoordinateSubcell`.

## Route

1. Reuse the selected-square footprint theorem for the physical Borel cell,
   Borel canonical footprint, and exact preimage equality.
2. Pull Borelness back through the actual derivative/`WithLp` coordinate map.
3. Apply `nsrs_frozenDerivative_weighted_productCOV_restrict` to this exact
   measurable source cell.
4. Use surjectivity of the same continuous linear equivalence and the exact
   preimage equality to replace its image by the literal canonical footprint.

## Gate

The result is a frozen-linear reference-measure calibration.  It deliberately
requires no claim about the live density, nonlinear inverse-COV Jacobian,
physical integrability, cylinder, allocation, base charge, tail, coarea, or
posterior.

# G2-2 affine selected-square area-ball shrink blueprint (2026-09-24)

## Goal

Given the same anchored allocation `A`, label `i`, retained inverse window
`W`, selected-square criterion at radius `δ`, and retained area window
`Warea`, shrink only `δ` to a positive `δ' ≤ δ` such that the exact
selected-chart image of the new square lies in the area ball.

## Atomic chain

1. The exact Euclidean selected coordinate is continuous at anchored centre
   `q` and sends `q` to `p0`.
2. The preimage of `closedBall p0 Warea.radius` is a neighbourhood of `q`.
3. Choose a positive ambient ball inside that preimage.
4. Use the explicit affine global coordinate to choose a positive coordinate
   square whose ambient pullback lies in this ball.
5. Set `δ' = min δ η`.  Coordinate-square monotonicity makes the new
   physical square a subset of the old square.
6. Preserve the original canonical COV certificate, local-source incidence,
   selected-source incidence, inverse-window incidence, and labelled physical
   base incidence by set monotonicity.
7. Package the result as `AffineSelectedSquareCommonCertifiedWindow`.
8. Derive Borel footprint measurability and certified tangent-ball
   containment.  With exact canonical-child image incidence, instantiate
   `AffineSameCrossImageAreaCertificate`.

## Failure gate

The proof must shrink the same physical square and retain `A/i/W/r/c`.
Changing the anchor, selecting another allocation label, replacing the
selected chart by the global affine chart, or using an ambient-ball bound as
if it were a coordinate-ball bound invalidates the composition.


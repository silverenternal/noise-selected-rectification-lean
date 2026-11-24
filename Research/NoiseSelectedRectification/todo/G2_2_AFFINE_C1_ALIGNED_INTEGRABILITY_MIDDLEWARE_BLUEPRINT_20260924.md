# G2-2 affine C1-aligned integrability middleware blueprint (2026-09-24)

Status: `passed` after focused kernel replay.

## Human statements

For one `AffineC1AlignedFirstNormalTubeCell Q`, a compatible Gaussian prior,
and any noise level `epsilon`:

1. The physical Gaussian likelihood is integrable on the exact bounded open
   square `Q.P.cell`.  Embed that square in the continuous global inverse
   image of the corresponding closed coordinate ball, which is compact, then
   restrict the existing compact-set Gaussian integrability theorem.
2. The exact coordinate preimage
   `e ⁻¹' (selectedChart '' Q.P.cell)` is open and therefore measurable.
3. Coordinate integrability follows if the exact chart image is contained in
   a compact `K` which itself lies in `Q`'s inverse-agreement/C1 ball.  This is
   the minimal retained compact-containment middleware.

## Atomic proof skeleton

1. Prove the open coordinate square lies in the closed product ball of radius
   `Q.P.squareRadius` using the product max norm.
2. Transport that ball through the continuous explicit global inverse and
   use its exact left-inverse identity to contain `Q.P.cell` in the compact
   image.
3. Apply
   `integrableOn_gaussianDensity_mul_residualGaussianLikelihood_of_isCompact`
   to the compact image and restrict to `Q.P.cell`.
4. Prove `Q.P.cell` open, its selected-chart image open, and its derivative
   equivalence preimage open.
5. Under a supplied compact sandwich `chart '' Q.P.cell ⊆ K ⊆ inverseBall`,
   instantiate the existing compact live-Jacobian integrability theorem and
   restrict from `e ⁻¹' K` to the exact coordinate preimage.

## Failure gate

Pointwise `C¹` on an open inverse ball plus boundedness of a subset does not
by itself imply integrability of a derivative determinant near the ball
boundary.  The coordinate-integrability theorem must therefore retain either
a compact containment margin or a direct integrable domination premise.

Likewise, local `C¹` on the inverse ball does not prove global measurability
of the total fallback-defined live density required by the current consumer.
This node does not promote local regularity to that global claim.

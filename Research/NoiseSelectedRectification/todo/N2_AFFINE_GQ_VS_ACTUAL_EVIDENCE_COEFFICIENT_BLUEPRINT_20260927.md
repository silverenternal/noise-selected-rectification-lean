# Affine `G_q` versus actual evidence coefficient (2026-09-27)

**State:** passed counterexample to literal coefficient identification. The
global `G_q` budget remains useful as an upper charge; it is not the exact
likelihood coefficient consumed by mass conservation.

## Lean-facing statement and predecessor graph

Use the existing affine `NSRSFibreSkeleton` with its standard Gaussian prior,
single horizontal zero-fibre stratum of Hausdorff dimension one, and actual
residual likelihood. The new declarations in
`N2AffineGqVsActualEvidenceCoefficient20260927.lean` prove:

```text
closedGridDerivedIntrinsicGqIntegrand 0 affineSheetNSRSSkeleton ...
  (affineSheetHorizontalParam t) = 4 * exp (-t²/2)

closedGridIntrinsicGqStratumMass 0 affineSheetNSRSSkeleton ... ()
  = ENNReal.ofReal (4 * sqrt (2*pi))

¬ Tendsto (actualFullEvidence epsilon / epsilon) (𝓝[>] 0)
    (𝓝 (literalGlobalGqMass 0).toReal).
```

Predecessors are the literal affine closed-grid integrand and budget from
`N1AffineClosedGridGqBudget20260924`, the physical horizontal parametrization
and Gram identity from `N1AffineHorizontalGaussianTransport20260924` and
`N1AffineCramerNormalGram20260924`, and the independently proved actual full
evidence limit `1` from `N3AffineActualFullEvidenceLimit20260926`.

## Atomic proof and failure gate

At `q=0`, each of the three powered correction terms is `1`, whatever the
closed-grid radius and Taylor remainder. The normal Gram is exactly `1` in
this affine chart. Thus the literal `G_0` bracket is `4` and its base density
is `4 exp(-t²/2)`. The Hausdorff measure of the horizontal line is the map of
Lebesgue measure through the isometric parametrization. The Gaussian integral
gives the full `G_0` mass `4 sqrt(2*pi)`, strictly above `1`.

The actual likelihood has standard two-dimensional Gaussian prior density
`(2*pi)⁻¹ exp(-(v²+t²)/2)` and a normal likelihood factor
`exp(-v²/(2 epsilon²))`. Normal rescaling contributes `sqrt(2*pi)`, leaving
the normalized tangent density `(2*pi)⁻¹/² exp(-t²/2)` and total coefficient
`1`. `N3AffineActualFullEvidenceLimit20260926` proves this directly for the
same physical model. Uniqueness of limits then proves the displayed negative
`Tendsto` theorem.

The affine normal Gram is `1`, so no determinant convention can remove this
counterexample. The discrepancy comes from the Gaussian prior normalizer and
the three positive closed-grid budget terms. Removing the closed-grid
corrections would define a different object, and its normalization still
would need the actual normal Gaussian integration.

## Consequence for the mass-conservation route

The exact charge conservation proved in
`N2CertifiedGqCoefficientConservation20260927.lean` cannot instantiate its
full-evidence `Tendsto` premise with the literal `G_q` total, already at
`q=0` in this clean constant-rank affine model. A valid successor must
identify a separate *physical likelihood coefficient* on the same allocation,
prove its cell limits and full limit, and then prove conservation of those
coefficients. A one-sided comparison to `G_q` is appropriate for domination
and tails, but cannot be promoted to equality of actual evidence limits.

## Verification

`lake env lean Research/NoiseSelectedRectification/N2AffineGqVsActualEvidenceCoefficient20260927.lean`
passed. All five `#print axioms` outputs contain only `propext`,
`Classical.choice`, and `Quot.sound`.

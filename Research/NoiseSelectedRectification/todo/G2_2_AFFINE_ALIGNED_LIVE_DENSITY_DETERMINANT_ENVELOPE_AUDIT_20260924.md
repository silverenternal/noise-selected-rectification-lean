# G2-2 affine aligned live-density determinant-envelope audit (2026-09-24)

## Literal-object audit

| Object | Module expression | Audit result |
|---|---|---|
| aligned cell | `P : AffineAlignedFirstNormalTubeCell q hnonescape` | unchanged |
| centre | `P.R.A.allocation.anchored.center 0` | unchanged |
| frozen linear coordinate | `affineAlignedSelectedDerivativeEquiv P` | abbreviation of the exact `euclideanRankSelectedProductDerivativeEquiv` used by `affineAlignedLiveInverseCOVDensity` |
| source density | `affineAlignedLiveInverseCOVDensity P prior epsilon` | literal live density; no seed replacement |
| product density | `frozenHaarPulledProductDensity (affineAlignedSelectedDerivativeEquiv P) ...` | literal frozen-Haar pullback |
| normal window | `alignedNormalWindow P` | exact projection used by the proved cylinder |
| tangent domain | `canonicalOwnedBaseFootprint ... P.cell` | exact same-cell footprint |
| tangent weight | `alignedEnvelopeBaseScale P` | exact positive `min (P.R.c 0) 1`, already proved `<= P.R.c 0` |
| determinant evaluation point | `e.symm (WithLp.toLp 2 p)` | exact preimage in `frozenHaarPulledProductDensity` |

## What the estimate uses

The live density contains three nonnegative analytic factors after the local
inverse determinant: the prior normalizing constant, Gaussian weight, and
residual likelihood.  For positive `epsilon`, the last two are at most one.
The frozen pullback then contributes exactly its declared
`linearProductHaarFactor`.  Nothing in this reduction identifies a local
inverse with the explicit global affine inverse.

The normal envelope is constant on the projected normal window.  Its
integrability comes from the already proved containment
`alignedNormalWindow P ⊆ alignedNormalBoundingBall P`; it is not a claim that
the projected window equals a ball.

## Remaining typed obligation

The only nonstructural premise of the product-envelope theorem is

```lean
affineAlignedLiveInverseDeterminant P
  ((affineAlignedSelectedDerivativeEquiv P).symm (WithLp.toLp 2 p)) ≤ H
```

on the literal normal-window/base-footprint product.  This is strictly weaker
and more faithful than assuming domination by the pre-existing synthetic
`affineCoupledDensity`.  Closing it requires either:

1. an equality of the selected local inverse with an explicit affine inverse
   on an open neighbourhood of every relevant preimage, followed by an exact
   derivative calculation; or
2. compactness plus continuity of that same derivative on a common open
   inverse window.

An equality only on a set, without neighbourhood information, is
insufficient to identify derivatives at boundary points.

## Non-claims

This module does not identify the live density with `affineRawFrozenSeed` or
`affineCoupledDensity`.  It does not close inverse-window regularity,
canonical charge, tail, posterior, coarea, novelty, or publication claims.


# N1 → G2 affine selected live-density restriction audit (2026-09-24)

## Symbol-level source audit

| Object | Definition/producer | What it proves | Missing edge |
|---|---|---|---|
| `rho` in the generic frozen-Haar route | local `let rho` in `nsrs_frozenHaar_inverseCOV_density_match` | reciprocal-Haar cancellation for a density built from the selected local inverse Jacobian, Gaussian prior, and likelihood | no affine evaluation or equality to the global raw seed |
| `affineRawFrozenSeed affineGlobalProductWithLpEquiv` | reciprocal global Haar factor times `affineExplicitRawDensity` | exact global raw/frozen calibration | synthetic seed, not the generic live inverse-COV density |
| `affineSelectedSource q` | actual strict-IFT chart source | source membership only | it contains no density field or density equation |
| selected canonical square | `exists_affineSelected_square_canonical_weightedProductTransport` | Borel physical square, Euclidean selected source containment, canonical footprint and weighted RN/product transport | no density factor or live COV formula |

`euclideanRankSelectedProductChart_source` is the exact source rewrite that
connects the canonical-square theorem's Euclidean source containment to the
orthogonal selected-source premise.  It licenses restriction of an *already
supplied* equality and nothing more.

## Result

`G2_2AffineSelectedSquareCanonicalLiveDensityRestriction20260924` is passed
as conditional middleware.  Its theorem returns the same physical square and
weighted RN/product transport as the selected canonical square theorem, plus
the live/seed equality on that square.

## Blocker

The actual affine selected chart exports no named live `rho`, and no existing
producer proves its local inverse-COV expression equals
`affineRawFrozenSeed affineGlobalProductWithLpEquiv`.  The raw envelope cannot
identify that equality; the checked zero-density countermodel in
`G2_2AffineRawFrozenDensityIdentificationObstruction20260924` rules out that
inference.  The remaining producer must state a common selected-chart/global
coordinate inverse identity and derive the exact Jacobian/prior/likelihood
formula, including the Haar factor, on the selected source.

No canonical cylinder, `sliceCharge`, tail, coarea, posterior, or NSR-S claim
follows from this restriction.

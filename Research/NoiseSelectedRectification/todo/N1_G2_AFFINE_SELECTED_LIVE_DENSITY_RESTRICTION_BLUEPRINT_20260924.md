# N1 → G2 affine selected live-density restriction blueprint (2026-09-24)

## Exact boundary

The N1 affine source-side accounting uses a live normal/Gram weight.  The
G2-2 frozen-Haar COV consumer instead accepts a Euclidean density
`rho : Plane → ℝ≥0∞` through
`frozenHaarPulledProductDensity e rho`.  On the affine selected chart, the
only proved raw calibration is for the synthetic
`affineRawFrozenSeed affineGlobalProductWithLpEquiv`.

The atomic middleware takes the explicit external premise

```lean
∀ w ∈ affineSelectedSource q,
  rho w = affineRawFrozenSeed affineGlobalProductWithLpEquiv w
```

and restricts it to the literal ambient square `cell` returned by
`exists_affineSelected_square_canonical_weightedProductTransport`.  The same
existential retains that square's Borel source facts and frozen
Haar-weighted RN/product transport.

## Lean-facing target

`exists_affineSelected_square_canonical_weightedProductTransport_liveDensity_eq_seed`
returns the exact `r`, `c`, `δ`, canonical COV certificate, cell
measurability/source containment, canonical coordinate-footprint
measurability, weighted product transport, and

```lean
∀ w ∈ affineSquareAmbientPullback
  (affineSheetGlobalProductCoordinate (q : Plane)) δ,
  rho w = affineRawFrozenSeed affineGlobalProductWithLpEquiv w.
```

## Proof skeleton

1. Obtain the selected/canonical square and its weighted RN/product transport.
2. Use its physical-cell containment in the Euclidean selected chart source.
3. Rewrite that source through `euclideanRankSelectedProductChart_source` to
   the strict-IFT `rankSelectedOrthogonalProductChart` source.
4. Apply the supplied selected-source equality pointwise.

## Failure gate

This cannot synthesize `rho` or prove the supplied equality.  The available
generic live inverse-COV formula is local to a selected chart, while
`affineRawFrozenSeed` is calibrated from the global raw coordinate.  An
envelope cannot close the equality (`G2_2AffineRawFrozenDensityIdentificationObstruction20260924`).
If step 3 did not expose the same source, the result would stop at an explicit
source-equality interface; it must not identify density values by source
incidence alone.

## Scope

The theorem is a conditional restriction lemma.  It supplies no physical
inverse-COV identity, nonlinear COV integrability/window, cylinder,
allocation, `sliceCharge`, tail, coarea, posterior, or NSR-S conclusion.

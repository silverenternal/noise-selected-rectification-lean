# G2-2 affine cross-indexed base-footprint transport blueprint (2026-09-24)

## Registered interface

`G2_2AffineCrossIndexedBaseFootprintTransport20260924`
adds the exact conditional composition
`affineSelected_baseFootprint_le_sameCanonical_sliceCharge`.

For fixed `x`, `cell`, anchored index `i`, and retained canonical index `k`,
its sole new semantic premise is

```text
∫ baseWeight over canonicalOwnedBaseFootprint(x, cell)
  ≤ c(i) * H¹(affineJointImage(A, hnonescape, hne, (i,k))).
```

It concludes the left side is bounded by literal `sliceCharge(..., k)` by
composing with N1's checked same-child cross-image charge.

## Boundary

The premise is intentionally not constructed from the selected-square
footprint/RN-product result.  That result gives a coordinate footprint and a
frozen product-measure calibration, whereas the premise requires a weighted
base-to-actual-zero-slice map for the same allocated child.  In particular it
does not identify a raw rectangle or global-coordinate pullback with `cell`.

## Required future producer

A discharge must supply one fixed child and prove its weighted derivative
kernel footprint maps to its exact `(i,k)` `affineJointImage`, with the stated
measure inequality.  It must preserve the selected source, canonical child,
and all indices; a union cover or raw same-child charge is insufficient.

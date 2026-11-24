# G2-2 affine selected-square/raw-rectangle set bridge audit (2026-09-24)

The checked relation is exactly

```lean
affineSquareAmbientPullback p δ ⊆
  affineExplicitRawRectangle (|p.1| + δ) (|p.2| + δ)
```

It is a common-global-coordinate inclusion only. Its raw radii depend on the
selected-square centre `p`; consequently it neither identifies a prescribed
fixed raw tube nor provides the reverse containment. The raw rectangle remains
a closed origin-centred object, whereas the square is open and centre-dependent.

The canonical derivative-coordinate source is separately `e ⁻¹' (chart ''
cell)`. This inclusion does not map to it, nor establish selected source
containment for the enlarged raw rectangle, canonical allocation, same-child
zero-section, reference-measure equality, live density, cylinder, or
`sliceCharge`. No tube, coarea, tail, posterior, or NSR-S conclusion follows.

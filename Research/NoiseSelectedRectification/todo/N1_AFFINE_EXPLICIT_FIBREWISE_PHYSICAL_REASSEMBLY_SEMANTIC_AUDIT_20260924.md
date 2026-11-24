# N1 affine explicit fibrewise physical reassembly semantic audit (2026-09-24)

## Literal chart and inverse

The physical chart is exactly the project object
`affineExplicitGlobalChart q`, followed by the already registered
`affineSheetGlobalProductCoordinate`.  The inverse uses the matching
`affineSheetGlobalProductCoordinateInv` and adds the same centre `q`.
Both inverse identities are proved; no selected-source chart is substituted.

## Literal cells

Each `affineExplicitFibrewisePhysicalCell q normalWindow base n` is
definitionally the preimage of
`normalWindow ×ˢ disjointifyCover base n` under that exact composite chart.
The normal window, tangent candidate family, owner index, centre, and maps stay
unchanged through every theorem.

The image theorem proves equality with the coordinate owner, not only
containment.  Conversely, the cell equals the image of the same coordinate
owner under the explicit inverse.

## Reassembly meaning

The union of the physical cells is exactly

```text
affineExplicitProductChart q ⁻¹'
  (normalWindow ×ˢ ⋃ n, base n).
```

Its chart image is exactly the displayed coordinate cylinder.  Consequently
the family gives an actual fibre-preserving physical reassembly and supports
countable additivity for every ambient measure.

## Non-claim boundary

The construction is fixed at one explicit affine centre `q`.  It does not
prove that these physical cells are canonical selected-source cells, that
their base owners lie in canonical children, or that their tangent measures
equal canonical `sliceCharge`.  Those require separate literal bridges.


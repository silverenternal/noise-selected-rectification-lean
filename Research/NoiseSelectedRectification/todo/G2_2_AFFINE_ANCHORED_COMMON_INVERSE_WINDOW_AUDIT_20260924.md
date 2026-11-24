# G2-2 affine anchored common inverse-window semantic audit (2026-09-24)

## Data-loss audit

The fixed-source common-window theorem provides target containment and exact
agreement of the metric local inverse with the selected chart inverse.  In
`exists_parameterized_actualSlice_zeroFibre_area_assembly`, local coordinate
bounds are used while constructing each cell, but the returned tuple retains
only measurability, continuity, image equality, ambient common-window image
containment, and the area sum.  It does not return an inverse-coordinate
window or actual/chart inverse agreement.

Thus injectivity on a later independently supplied selected footprint cannot
be recovered from the current allocation structure alone.

## Literal-object audit

The new middleware uses:

- the same `A`, anchored centre `i`, and `actualZeroSlice` throughout;
- the exact `euclideanRankSelectedProductChart` at that centre;
- the literal frozen coordinate `(p₀.fst,t)` used in `actualZeroSlice`;
- the same ambient cell `A.allocation.anchored.ambientCell i` when constructing
  the earlier alignment structure.

No global affine chart, canonical child, raw rectangle, alternate inverse, or
index substitution occurs.

## Claim boundary

The theorem proves injectivity and source containment only after explicit
window and physical-base incidence data are supplied.  It does not construct
such a window for the existing `A`, identify a selected square with an
anchored ambient cell, choose a canonical child, or prove area/charge/tail
claims.

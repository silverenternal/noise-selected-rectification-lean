# N1 affine physical-to-selected map measurability blueprint (2026-09-24)

## Target

Prove `Measurable (affineAlignedPhysicalToSelectedProduct P)` for the literal
map used by the corrected-measure transport chain.

## Route

Unfold the map, rewrite `rankSelectedOrthogonalProductChart` by
`rankSelectedProductCoordinate_eq_chart`, and apply continuity/measurability
from `contDiff_rankSelectedProductCoordinate`.

No local-cell restriction or replacement map is permitted.

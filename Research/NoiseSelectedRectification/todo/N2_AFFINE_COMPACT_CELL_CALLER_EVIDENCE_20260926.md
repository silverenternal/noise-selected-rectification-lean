# N2 affine compact-cell caller evidence (2026-09-26)

`N2AffineCompactCellCaller20260926.lean` proves
`isCompact_affineExplicitFibrewisePhysicalCell_of_disjointified_tangent_compact`.
For a fixed affine centre and normal radius, if every ordered tangent owner
`disjointifyCover base n` has an explicit `IsCompact` certificate, then the
physical owner is compact.  The proof rewrites the owner as the image of
`affineUniformNormalWindow R × disjointifyCover base n` under the continuous
explicit inverse chart, using `isCompact_Icc.prod` and `IsCompact.image`.

The hypothesis is deliberately on the disjointified owner.  Measurability or
compactness of an undisjointified parent does not imply compactness after
subtracting earlier measurable pieces.  The theorem therefore supplies a
usable caller premise for `N2FiniteCompactHeadUniformTail20260926` while
leaving the generic allocation compactness and physical Hausdorff transport
open.

Validation: `lake env lean Research/NoiseSelectedRectification/N2AffineCompactCellCaller20260926.lean` passed; no `sorryAx`.

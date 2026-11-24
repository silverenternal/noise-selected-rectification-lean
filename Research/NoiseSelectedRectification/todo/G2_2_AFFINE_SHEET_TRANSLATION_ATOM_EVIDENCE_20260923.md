# G2-2 affine-sheet translation atom — evidence (2026-09-23)

`G2_2AffineSheetTranslationAtom20260923.lean` proves the unconditional
finite-dimensional symmetry that is available for the literal affine NSR-S
calibration.  For every horizontal displacement it proves:

- invariance of the actual Euclidean residual `affineSheetPlaneForward`;
- invariance of the literal zero stratum;
- equality of `fderiv` at all ambient base points;
- exact transport of every ambient open metric ball; and
- equivariance of the explicit horizontal projection onto the literal sheet.

The declarations use no `sorryAx` (the focused `#print axioms` output has
only the ordinary Lean logical/classical axioms).

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetTranslationAtom20260923.lean
```

Status: passed on 2026-09-23.

## Exact boundary

This does **not** prove a uniform value of
`IsReciprocalGridCanonicalOwnedCOVCell`.  That predicate uses the source of
`rankSelectedOrthogonalProductChart`, which is selected by a general local
inverse construction.  The current interface provides openness and membership
at its base point but contains no theorem that these selected sources commute
with horizontal translations.  The atom isolates the remaining sufficient
bridge: translation equivariance of the selected rank chart itself (hence its source,
coordinate map, and derivative) would transport one explicit grid certificate
to all points of the affine sheet.

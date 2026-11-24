# G2-2 affine canonical-certificate source transport blueprint (2026-09-24)

## Human statement

Expand the full reciprocal-grid canonical owned-COV predicate for the literal
affine sheet and separate its formula-controlled fields from its selected
strict-IFT source field.  The canonical ambientized affine chart has identity
derivative at every point.  Hence positivity, measurability, injectivity,
derivative correctness, determinant lower bound, determinant oscillation,
zero-slice recognition and target-fibre ownership all hold uniformly once the
literal ball is contained in the actual selected source.

The only remaining translation premise is therefore containment of the
translated ball in the actual translated `.source` selected by strict IFT.

## Lean objects

The proof retains:

```lean
localCOVCellSource
rankSelectedOrthogonalProductChart ... .source
localCOVCellChart
localCOVCellDerivative
canonicalTargetToAmbient
IsReciprocalGridCanonicalOwnedCOVCell
```

No global explicit affine chart replaces the selected chart.

## Atomic proof

1. Prove the projected-residual derivative is constant in the evaluation
   point and use canonical ambientization to show the actual local-COV
   derivative is the ambient identity everywhere.
2. Given only ball containment in the actual selected source, reconstruct all
   eleven fields of `IsCanonicalOwnedCOVCell` at reciprocal radius and lower
   bound `1/(n+1)`.
3. Use full output rank to identify the projected zero slice with the literal
   affine fibre globally.
4. Define source-ball transport at the same `n`.
5. Rebuild the complete certificate after translation and feed it to the
   existing full-certificate transport middleware.

## Falsification gate

Reject the result if it treats formula equivariance as equality of selected
strict-IFT sources, changes the grid index, or replaces the actual `.source`
with `Set.univ`.  The source transport premise may be retired only by a theorem
about Mathlib's actual selected `toOpenPartialHomeomorph` source or by changing
the canonical construction itself to use an explicit global chart.

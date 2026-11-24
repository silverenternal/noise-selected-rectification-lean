# G2-2 affine canonical-cell translation middleware blueprint (2026-09-24)

## Human statement

For the literal affine sheet, every point of the horizontal zero fibre is a
horizontal translate of the literal origin.  Therefore a reciprocal-grid
canonical owned-COV certificate at the origin becomes one uniform certificate
on the whole sheet as soon as a producer proves that the **same grid index**
is preserved by horizontal translation.  The existing affine residual-capture
theorem then yields the actual `HasCanonicalNearLevelNonescape` predicate.

## Lean-facing statement and predecessors

The new module uses the actual objects

```lean
affineSheetHorizontalTranslation
IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton ...
HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton ...
```

and introduces no replacement chart or physical region.  Its predecessors are:

1. `affineSheetHorizontalTranslation` and its product-coordinate formula;
2. pointwise existence of an actual reciprocal-grid canonical certificate;
3. `affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid`.

The only new producer hypothesis is literal certificate transport:

```lean
forall n q a,
  IsReciprocalGridCanonicalOwnedCOVCell ... q n ->
  IsReciprocalGridCanonicalOwnedCOVCell ... (translateSubtype a q) n
```

It preserves the same `n`; no minimizer, radius, chart, determinant, density,
or cell is silently identified.

## Atomic proof skeleton

1. Define the literal affine-sheet origin as `pairToPlane (0,0)` with its
   proof of stratum membership.
2. Define horizontal translation on the stratum subtype.
3. Prove that every subtype point `q` equals translation of the origin by
   `(planeToPair q).1`, using `q.property` for the zero vertical coordinate.
4. Choose one actual reciprocal-grid certificate at the origin.
5. Transport that exact certificate and its exact natural index to every
   sheet point using step 3.
6. Feed the resulting uniform certificate to the existing residual-capture
   bridge and conclude actual canonical near-level nonescape.

## Falsification and retirement gate

The module must be rejected if it replaces the actual reciprocal-grid
predicate by selected-source containment alone, changes the chosen grid index
under translation, or concludes nonescape without invoking the actual
canonical-region bridge.

The remaining hypothesis is retired only by a proof that the complete actual
`IsReciprocalGridCanonicalOwnedCOVCell` certificate transports horizontally.
Formula-level chart equivariance and pointwise open-source balls do not prove
that hypothesis because the strict-IFT source is an opaque selected set.


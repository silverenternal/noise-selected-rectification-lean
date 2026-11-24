# G2-2 affine explicit global physical consumer blueprint (2026-09-24)

Status: **implemented locally; registration left to the integration owner.**

## Problem and predecessor edge

The generic canonical route defines its physical cells from the literal
sources selected by `rankSelectedOrthogonalProductChart`.  The affine global
product coordinate is a different map, and its source is not definitionally
the selected strict-IFT source.  The obstruction in
`G2_2AffineGlobalChartCanonicalBridgeObstruction20260924` therefore forbids
silently using the global coordinate as an
`IsReciprocalGridCanonicalOwnedCOVCell`.

The predecessor atoms used here are instead literal and already registered:

1. `affineSheetGlobalProductCoordinate` and its explicit inverse;
2. left/right inverse identities and measure preservation of that inverse;
3. the explicit global COV consumer with source `Set.univ`;
4. the literal affine `intrinsicMeasure` and proved closed-grid `G_q` budget.

## Lean-facing target

Build an affine-only producer carrying exactly:

```lean
physicalRegion : Set (NSRSAmbient 2)
allocatedCell : ℕ → Set (NSRSAmbient 2)
physicalRegion = affineSheetIdentityExplicitConsumer.source
Function.LeftInverse affineSheetGlobalProductCoordinateInv
  affineSheetGlobalProductCoordinate
Function.RightInverse affineSheetGlobalProductCoordinateInv
  affineSheetGlobalProductCoordinate
(affineSheetGlobalProductCoordinate z).1 =
  lineToScalar (affineSheetNSRSSkeleton.residual z)
MeasurePreserving affineSheetGlobalProductCoordinateInv volume volume
Pairwise (Function.onFun Disjoint allocatedCell)
(⋃ n, allocatedCell n) = physicalRegion
```

The one nonempty physical cell is the whole registered global source.  Its
zero-slice is the literal `affineSheetNSRSSkeleton.zeroFibre`, and its charge
is the existing closed-grid `intrinsicMeasure` of that set.  Prove the charge
series finite and its `NNReal` values summable from the already proved affine
budget.  Prove that both scalar and bounded-test likelihood integrals over
the same physical complement are zero.

## Atomic proof skeleton

1. Unfold the registered explicit consumer source and prove it is `univ`.
2. Use one cell at index zero and empty cells at every other index; prove
   measurability, pairwise disjointness, and exact coverage.
3. Prove the first global coordinate is exactly the scalar value of the
   literal affine residual, then package this guard with the exact global
   coordinate, inverse, ambient measures, region, and cell family in
   `AffineExplicitGlobalPhysicalProducer`.
4. Intersect the cells with the literal zero fibre and evaluate the charge
   series at its unique nonzero term.
5. Apply `intrinsicMeasure_zeroFibre_lt_top_of_affine_closedGridBudget` with
   `affineSheet_hasClosedGridIntrinsicGqBudget`.
6. Reassemble an arbitrary ambient integral as the sum over the same explicit
   allocation, then specialize it to the true residual-Gaussian evidence.
7. Rewrite the complement of the allocated region to `∅` for the exact tail
   integrals.

## Failure and retirement gate

This producer is not a term of `IsReciprocalGridCanonicalOwnedCOVCell`, does
not prove `HasCanonicalNearLevelNonescape`, and does not identify its cells
or charges with `nearLevelCanonicalAllocatedCell` or `sliceCharge`.  Any such
identification still requires equality or containment involving the actual
selected strict-IFT sources.  Retire any attempted proof that obtains those
canonical conclusions merely by rewriting `Set.univ` or by renaming the
global product coordinate.

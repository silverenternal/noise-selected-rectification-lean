# N1 affine budget-to-finite-charge composition — blueprint (2026-09-24)

**State:** registered build passed; trusted replay pending.

## Claim

For the literal `affineSheetNSRSSkeleton`, each `q`, and the same continuous
floor-refined allocation, floor coefficient, nonescape witness and nonempty
zero-fibre witness required by the existing cross-indexed consumer, prove

```text
Σ' (i,k), c(i) H¹(affineJointImage A hnonescape hne (i,k)) < ∞.
```

## Exact chain

1. `affineSheet_hasClosedGridIntrinsicGqBudget q` supplies the literal budget
   for `affineSheetNSRSSkeleton`, its registered clean witness, and its exact
   `affineSheetStratumDim`.
2. `intrinsicMeasure_zeroFibre_lt_top_of_affine_closedGridBudget` converts
   that same budget into finiteness of the same literal zero-fibre
   `intrinsicMeasure`.
3. `tsum_affineJointImage_weightedArea_lt_top_of_intrinsicMeasure_lt_top`
   consumes that exact measure and produces the product-indexed source-side
   weighted `H¹` series bound.

## Stopping rule

The output is an intrinsic zero-fibre accounting result. It establishes no
ambient normal-tube estimate, coarea formula, physical density transport,
tail, posterior, NSR-S, PDE, or OU statement.

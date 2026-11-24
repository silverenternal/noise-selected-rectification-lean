# N1 affine zero-fibre intrinsic-measure finiteness from global budget — blueprint (2026-09-24)

**State:** passed and now consumed by the registered affine budget producer.

## Lean-facing statement

For the literal affine skeleton, its literal `Unit → ℕ` dimension function,
and `q : ℕ`, prove

```text
HasClosedGridIntrinsicGqBudget(q, affineSheetNSRSSkeleton,
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1, affineSheetStratumDim)
→ intrinsicMeasure(q, affineSheetNSRSSkeleton,
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility,
    affineSheetStratumDim, affineSheetNSRSSkeleton.zeroFibre) < ∞.
```

## Proof atoms

1. `intrinsicMeasure_univ` identifies the total intrinsic measure with the
   exact stratum-mass `tsum`.
2. `zeroFibre ⊆ univ` gives the measure inequality for this exact measure.
3. The literal `HasClosedGridIntrinsicGqBudget` predicate is the assertion
   that the same `tsum` is not `∞`; `lt_top_iff_ne_top` closes the result.

## Historical boundary and present scope

The former affine budget gap is closed by
`N1AffineClosedGridGqBudget20260924`; this middleware is consumed in
`N1AffineBudgetFiniteChargeComposition20260924`.  Its scope remains only the
literal intrinsic measure and cannot replace the distinct physical, coarea,
tail, or posterior bridges.

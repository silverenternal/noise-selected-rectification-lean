# N1 affine derived physical-charge middleware — blueprint (2026-09-24)

## Lean-facing claim

Fix `q` and one uniform reciprocal-grid certificate for the literal affine
sheet.  Produce, existentially and from the registered constructors,

* a `ContinuousFloorRefinedAnchoredSliceAllocation` `A`;
* positive coefficients `c` and their literal closed-grid `G_q` floor;
* the canonical near-level nonescape witness derived from the same uniform
  certificate;
* the same-child bound for every cross-indexed actual image;
* summability of the resulting canonical `sliceCharge`; and
* finiteness of the one-time, globally disjoint cross-image weighted series.

Thus `A`, `c`, `hfloor`, nonempty fibre data, and every same-child incidence
are outputs, rather than caller-supplied assumptions.  The only input left is
the earliest unavailable geometric certificate

```lean
forall x : affineSheetPlaneStratum (),
  IsReciprocalGridCanonicalOwnedCOVCell ... x grid
```

## Atomic proof chain

1. Use
   `exists_affineSheet_continuousFloorRefinedAnchoredSliceAllocation q` to
   obtain `A`, `c`, positivity, and `hfloor` from the literal affine residual.
2. Use `affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid` to build
   the canonical nonescape datum and use the registered
   `affineSheet_zeroFibre_nonempty` witness.
3. Apply `affineJointCell_area_le_sameCanonical_sliceCharge` pointwise.  Its
   cross-indexed cell is already an actual intersection with child `k`, so no
   one-child selector is asserted.
4. Apply `summable_sliceCharge_toNNReal` using
   `affineSheet_hasClosedGridIntrinsicGqBudget q`.
5. Apply
   `tsum_affineJointImage_weightedArea_lt_top_of_affine_closedGridBudget` to
   the same `A`, `c`, floor, nonescape, and nonempty-fibre witnesses.

## Failure gate

The uniform-grid input cannot be erased from the current API merely from the
available pointwise certificates.  The checked countermodel in
`G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924` proves that
the quantifier move `forall x, exists n` to `exists n, forall x` is invalid.
Likewise, the cross-indexed conclusion cannot be collapsed to one child per
anchored cell: `G1_2AffineSingleChildSelectorObstruction20260924` proves that
disjoint exact union coverage does not imply such a selector.

## Non-claims

This middleware is a zero-slice physical-allocation result.  It proves no
ambient normal-tube COV, posterior estimate, or general NSR-S theorem.

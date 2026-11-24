# G2-2 local intrinsic `G_q` density-floor audit (2026-09-23)

## Checked atom

`G2_2LocalIntrinsicGqDensityFloor20260923.lean` has a focused successful
Lean replay:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2LocalIntrinsicGqDensityFloor20260923.lean
```

It contains two kernel-checked theorems, with only Lean's standard trusted
axioms (`propext`, `Classical.choice`, `Quot.sound`) reported by `#print axioms`:

1. `gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand` proves
   `gaussianWeight z / normalGram z ≤ G_q z` whenever `0 < normalGram z`.
   The proof uses only the positive `1` term of the literal closed-grid
   integrand; it does not claim its certificate selectors are continuous.
2. `exists_local_rankLocus_ennreal_density_floor_at_stratum_anchor` proves
   that for an explicit `x ∈ data.stratum alpha` there are `c > 0` and a set
   `U ∈ 𝓝[{z | normalRank z = normalRank x}] x` such that
   `c ≤ ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)`
   for every `z ∈ U`.

The floor is the ENNReal coercion of half the anchored principal term
`gaussianWeight x / normalGram x`. Strict positivity comes from literal-stratum
Gram positivity and the Gaussian exponential. Relative continuity comes from
`continuousOn_dataNormalGram_on_rank_locus` and global Gaussian continuity.

## Relation to canonical-slice refinement

`G2_2RefinedCanonicalSliceIntersection20260923.lean` proves literal set
identities for intersections of a refined local cell, a canonical allocated
cell, and the zero fibre. This atom can be used with
`P2NSRSCanonicalSliceChargeAreaLowerBound20260921` only after a caller proves
that its selected Borel intersection lies in the returned fixed-rank relative
neighbourhood `U` and in the relevant canonical allocated slice.

No such containment is derived from the refined allocation APIs. They give a
zero-fibre/canonical-slice set identity but do not make a refined cell
rank-pure or put its whole slice intersection in a given relative
neighbourhood. This atom therefore proves no same-cell charge estimate and
makes no physical-tail claim.

## Next exact bridge

For a local Borel subpiece `B`, prove all of:

- `B ⊆ U`, for the returned fixed-rank relative neighbourhood;
- `B ⊆ nearLevelCanonicalAllocatedStratumSlice ... k`;
- equality of canonical stratum dimension and `B`'s Hausdorff dimension; and
- an actual Hausdorff-area identity for `B`.

Then `ennreal_mul_localArea_le_sliceCharge` applies with this atom's `c`. This
is a local area-to-charge lower bound only; it does not supply
product-coordinate mass transport or a positive-normal cylinder for G2-2.

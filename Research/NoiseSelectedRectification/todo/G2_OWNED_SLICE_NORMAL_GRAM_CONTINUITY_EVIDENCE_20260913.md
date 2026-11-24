# Actual owned inverse-slice normal Gram continuity

Status: **proved from the existing F-side clean and ownership hypotheses**.

Source: `P2OwnedSliceNormalGramContinuity.lean`.
Blueprint: `todo/G2_OWNED_SLICE_NORMAL_GRAM_CONTINUITY_BLUEPRINT_20260913.md`.
Log: `todo/G2_OWNED_SLICE_NORMAL_GRAM_CONTINUITY_CHECK_20260913.log`.

`exists_owned_inverseSlice_normalGram_continuous_ball` takes only the actual
`NSRSFibreSkeleton data`, clean compatibility, local stratum ownership, and
membership of a base `x` in the literal stratum `alpha`. It derives a radius
`r > 0` around the actual tangent coordinate of `x` such that:

- `inverseTangentSlice data hclean x` maps that ball into `data.stratum alpha`;
- `data.normalRank` on the image equals `data.normalRank x`;
- `data.normalGram ∘ inverseTangentSlice` is `ContinuousOn` that ball;
- the inverse of this same actual normal Gram is `ContinuousOn` that ball.

The ambientization is internally fixed to
`canonicalTargetToAmbient data hclean x`; the caller supplies no chart,
continuous frame, normal-Gram bound, rank-stability certificate, or new
linear equivalence.

## Derived hypotheses reused

The source reads and applies
`P2NSRSFrozenSliceKernel.exists_owned_forward_finrank_range_eq_base_ball`.
That theorem already derives rank stability on the actual slice from clean
compatibility and ownership. It is not an additional assumption or an open
requirement for this local endpoint.

The other radius comes from
`P2NSRSFixedLevelSlice.exists_owned_c1_inverseTangentSlice_ball`, which
derives literal stratum ownership and C1 regularity at each point of the
ball. Intersecting these positive radii gives a continuous slice whose image
lies in the fixed-rank locus. The new cross-pivot field theorem then
composes directly with that slice. Its reciprocal version derives
nonvanishing from the actual canonical normal restriction's positivity.

This closes the local owned-slice rank/normal-Gram continuity connection.
No global statement that every stratum has one rank is needed for this
endpoint. Joint normal coordinates, product Jacobian, nonlinear coarea, and
global physical-cell budgets remain separate obligations.

## Verification

The initial check found the newly created constant-rank module's missing
OLean. It was compiled and the checked artifact was placed in the normal
project build directory before replaying this command from the repository
root:

```text
lake env lean Research/NoiseSelectedRectification/P2OwnedSliceNormalGramContinuity.lean
```

The final command exits 0. The exported theorem's transitive `#print axioms`
output contains only `propext`, `Classical.choice`, and `Quot.sound`.
No `sorryAx` or extra axiom is introduced. `git diff --check` passes.

# N2 disjointification/image characterization evidence (2026-09-26)

## Result

`N2DisjointificationImageCharacterization20260926.lean` proves the exact
conditional transport identity

```text
f '' disjointifyCover U n
  = disjointifyCover (fun k => f '' U k) n
```

for a globally injective map `f`. It also proves

```text
⋃ n, f '' disjointifyCover U n = f '' (⋃ n, U n).
```

The proof uses only the finite-prefix definition of `disjointifyCover`,
`Set.image_diff` under injectivity, and `Set.image_iUnion`. Lean verification:

```text
lake env lean Research/NoiseSelectedRectification/N2DisjointificationImageCharacterization20260926.lean
```

passed; the declaration boundary contains only `propext`, `Classical.choice`,
and `Quot.sound`.

## Scope and limitation

This is a reusable image-side middleware for an owner-cell refinement whose
single source map is injective. It does **not** establish injectivity of the
current NSR allocation chart, nor does it identify the existing physical
`globalCanonicalAllocatedCell` with an inverse-chart image. Therefore
`N2_DISJOINTIFICATION_TO_COV_IMAGE` remains blocked; this theorem records the
strongest exact replacement available under an explicit, checkable premise.

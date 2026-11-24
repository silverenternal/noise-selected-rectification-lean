# Actual affine selected finite head over a compact tangent core (2026-09-26)

## Blueprint and exact dependency

The common-frame disjoint Gaussian budget controls total mass but, by itself,
does not give a finite head whose normalized omitted mass is uniformly small
as noise vanishes. A normal-annulus partition can move mass toward arbitrarily
large indices. The missing geometric fact for the **actual** affine selected
allocation is that finitely many original open sources cover a whole normal
tube over any compact tangent core, and least-index selection assigns this
tube to finitely many initial selected cells.

`N2CommonFrameCompactCoreFiniteTube20260926.lean` proves the compact open-cover
tube lemma and that later disjoint cells avoid an initial-head tube.
`N2DisjointifyFiniteSourceHead20260926.lean` proves every raw-source point is
owned by a selected cell no later than its raw-source index, so a finite raw
head is absorbed by an initial selected head.
`N2AffineSelectedCompactCoreSourceTube20260926.lean` instantiates both atoms
using the actual noncomputably enumerated NSR-S affine source family, not a
new explicit allocation. Its strongest theorem is
`exists_initial_affine_selected_head_uniform_normal_tube`: for every compact
`K ⊆ ℝ`, there are `N` and `δ > 0` such that
`ball 0 δ × K` lies in the union of the first `N` **actual selected physical
cells**, all expressed in the common global affine product frame.

`N2CommonFrameFiniteHeadProductTail20260926.lean` then proves a product-measure
bound for any disjoint family with such an initial tube. The actual affine
instance `exists_initial_affine_selected_head_product_tail_bound` states that
the measure of all later real selected cells is at most the normal marginal
outside `ball 0 δ` times the full tangent mass, plus the full normal marginal
times the tangent mass outside `K`. This is an actual-cell statement, with no
same-cell zero-section projection premise.

## Verification

```sh
lake env lean Research/NoiseSelectedRectification/N2CommonFrameCompactCoreFiniteTube20260926.lean
lake env lean Research/NoiseSelectedRectification/N2DisjointifyFiniteSourceHead20260926.lean
lake env lean Research/NoiseSelectedRectification/N2CommonFrameFiniteHeadProductTail20260926.lean
lake env lean Research/NoiseSelectedRectification/N2AffineSelectedCompactCoreSourceTube20260926.lean
```

All focused checks exit 0; the exported theorems' `#print axioms` outputs list
only `propext`, `Classical.choice`, and `Quot.sound`. The final two modules
must have current `.olean` dependencies or be registered before a fresh
full-target build.

## Scope and next edge

The measure bound is not yet an epsilon-normalized mass tail. The next atom
instantiates its marginals using the exact global product likelihood identity
in `N2AffineGlobalPhysicalProductDensity20260926.lean`. It must prove that the
normal marginal has `O(epsilon)` total mass and that its mass outside every
fixed `ball 0 δ` is `o(epsilon)`; the tangent Gaussian tail outside growing
compact `K` then tends to zero. These are genuine analytic obligations and
must be checked before promoting a uniform finite-head conclusion.

`N1AffineLiveSelectedTailMajorant20260924.lean` treats a different
pair-indexed aligned-cell family and an epsilon-independent **unnormalized**
prior-mass tail. It cannot be silently applied to these actual
`nearLevelCanonicalAllocatedCell` cells or to an epsilon-inverse normalized
tail.

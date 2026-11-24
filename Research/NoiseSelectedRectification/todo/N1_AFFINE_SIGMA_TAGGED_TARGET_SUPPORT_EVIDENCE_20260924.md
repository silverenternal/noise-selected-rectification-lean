# N1 affine Sigma-tagged target support evidence (2026-09-24)

## Scope

`N1AffineSigmaTaggedTargetSupport20260924.lean` addresses only the second-stage
N1/G2 target-support and positive-component inputs of the countable COV caller.

## Result

Source disjointness implies disjoint target images when one common global map
is injective (`pairwiseDisjoint_image_of_injective`).  The existing local
selected maps do not supply that hypothesis.  More sharply,
`not_disjoint_images_of_cross_collision` proves that any equality between
images of points from two components prevents literal image disjointness.
Thus source ownership alone cannot justify untagged selected-image supports.

The middleware uses the dependent common target `Sigma Y`.  Component `i` is
pushed forward by `Sigma.mk i` and is supported on the literal fibre
`{z | z.1 = i}`.  These fibres are pairwise disjoint solely from unequal
indices, so overlap of the underlying selected images is harmless.  The final
theorem invokes the existing piecewise-map global caller with exactly these
supports and measures.

Positivity is supplied at a designated index of the same source-measure
family.  `exists_positive_component_of_designated` changes only the quantifier
shape required by assembly; it does not substitute a different local family.
For the live instantiation, the remaining geometric obligation is therefore
to place an existing single-cell positive-mass witness at one index of the
literal pair-indexed family.

## Verification boundary

Status: `passed_scoped; registered`.  Root focused replay passed; all six
printed endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.
The registered build completed 10,022 jobs and the transitive trusted boundary
checked 16,716 VPSP declarations with only those foundations.

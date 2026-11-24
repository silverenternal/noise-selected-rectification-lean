# G2-2 affine label-zero canonical-child localization audit

## Literal-object audit

The theorem
`exists_labelZero_selectedSquare_sameCrossImageAreaCertificate` uses:

- the same `ContinuousFloorRefinedAnchoredSliceAllocation A`;
- anchored label `0` throughout;
- the same `actualZeroSlice ... (A.allocation.anchored.center 0)`;
- the same inverse window `W` and certified area window `Warea`;
- the same local-COV radius and constant `r,c`;
- the caller-supplied canonical child index `k`;
- one smaller positive selected-square radius `δ'`.

No map, measure, integrand, centre, allocation, or child index is substituted.

## Semantic boundary

`AffineFirstAmbientCellNeighborhood A` closes the anchored-side topological
gap only: `ambientCell 0` is open and contains `center 0`.  It says nothing
about the independently constructed canonical allocation.

The canonical family is a measurable disjointification.  Its union covers the
zero fibre, so it gives pointwise membership in some child.  It does not make
that child a relative neighbourhood.  The checked theorem
`exists_first_disjointified_child_mem_but_not_relativeNeighborhood` gives the
same logical obstruction already at label zero: a first disjointified child
can contain the anchor while failing to contain any relative neighbourhood of
it.

Therefore the local hypothesis

```text
affineCanonicalChild hnonescape hne k ∈ 𝓝[zeroFibre] center₀
```

cannot be deleted using the current cover API.  Doing so would be precisely
the forbidden collapse from union coverage to a uniform child.

## Status

- physical selected-square image identity: **passed**;
- radius-preserving local child shrink: **passed**;
- label-zero same-cross-image area certificate under the exact relative
  neighbourhood hypothesis: **passed**;
- derivation of that hypothesis for the actual canonical allocation:
  **blocked** by absent local openness/interiority data for canonical children.


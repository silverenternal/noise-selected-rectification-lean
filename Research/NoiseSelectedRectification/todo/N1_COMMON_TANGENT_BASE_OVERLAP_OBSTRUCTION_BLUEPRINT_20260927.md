# N1 common tangent-base producer: collision obstruction (2026-09-27)

The conditional N1 producer in
`N1SummableOffFibrePhysicalCharge20260927.lean` derives summability if one
common tangent density `G` is integrated over **pairwise disjoint** tangent
bases `B_n` containing the projections of each whole selected curved image.
The exact missing geometric implication would be

```
canonical selected physical cells disjoint
  ⇒ there exist pairwise disjoint B_n containing every cell's tangent projection.
```

This implication is false for disjointified normal/tangent source discs. The
first disc contains `(tangent,normal)=(0,0)`; the later disc, after subtraction
of the first, contains `(0,9/10)`. Ambient cells are disjoint, yet both
tangent projections contain `0`. The new Lean theorem
`projected_collision_forbids_disjoint_bases` proves the exact general
necessity: two points in different cells with equal tangent coordinate rule
out all disjoint projected-base families. The theorem
`two_disc_common_tangent_bases_impossible` instantiates it on the equal-radius
two-disc model.

This is a set-theoretic obstruction to one proposed **producer**, not to
generic coarea itself. It does not assert that the actual noncomputably
selected periodic/affine canonical source balls have this exact collision.
For those actual cells, an alternative F-side theorem would need either:

1. an owner refinement assigning each tangent coordinate only once while
   retaining full off-fibre image coverage;
2. a bounded-overlap tangent projection estimate with a quantitative
   Gaussian-weighted multiplicity bound; or
3. a direct physical normal/tangent charging inequality that avoids
   projecting whole disjoint cells to disjoint bases.

The existing periodic actual selected-cell sheet tail theorem controls the
same original allocation by compact-head geometry, but it gives an eventual
global tail, not the per-cell `K_n` with `∑K_n<∞` demanded by this route.
`N1_GENERIC_PHYSICAL_COAREA` therefore stays blocked on its F-side
off-fibre producer.

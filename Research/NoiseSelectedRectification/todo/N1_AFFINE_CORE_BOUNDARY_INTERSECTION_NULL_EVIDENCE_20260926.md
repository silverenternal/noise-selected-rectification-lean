# N1 affine core/boundary intersection nullity evidence (2026-09-26)

## Kernel-checked artifact

`N1AffineCoreBoundaryIntersectionNull20260926.lean`

The module proves:

- `affineAnchoredCanonicalCrossImage_diff_core_subset_boundary`: the portion
  removed from a pair-specific canonical cross-image when restricting to its
  relative-interior safe core is a subset of the named canonical boundary
  remainder;
- `measure_affineAnchoredCanonicalCrossImage_diff_core_eq_zero`: if that
  boundary remainder is null for a measure `μ`, then the removed cross-image
  portion is `μ`-null, by monotonicity of measure.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCoreBoundaryIntersectionNull20260926.lean
```

Result: passed. The declarations report only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` or project theorem axiom is used.

## Scope boundary

This is a boundary-removal handoff for a fixed pair and measure. It does not
prove candidate coverage, local COV, H1/2D identification, ambient tube
containment, or physical transport.

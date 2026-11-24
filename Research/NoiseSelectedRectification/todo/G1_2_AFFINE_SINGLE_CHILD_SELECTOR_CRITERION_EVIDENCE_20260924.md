# Affine single-child selector criterion evidence (2026-09-24)

## Checked middleware

`G1_2AffineSingleChildSelectorCriterion20260924.lean` proves:

- `hasAffineSingleCanonicalChildSelector_iff_exists_jointCell_eq`:
  `HasAffineSingleCanonicalChildSelector A hnonescape hne` is equivalent to
  existence of `selector` such that the selected same-chart joint cell equals
  the original anchored tangent cell for every `i`;
- `exists_affineAnchoredCanonicalSliceBridge_of_jointCell_eq`: that equality
  constructs the pre-existing `AnchoredCanonicalSliceBridge` with exactly the
  supplied selector.

The proof keeps each intersection in the tangent type associated with the
same anchored child.  It uses no inter-chart identification, measure,
coarea, density, or tail inference.

## Semantic disposition

This is an interface characterization and sufficient constructor, not a new
construction of the required equality.  Existing canonical union coverage and
cross-indexed reassembly do not prove it: one anchored tangent cell may split
between canonical children.  Thus the affine allocation still has no
single-child selector or `AnchoredCanonicalSliceBridge` until a genuine
refinement/containment producer is supplied.  Cross-indexed reassembly remains
the valid available route.

## Replay

```sh
lake build Research.NoiseSelectedRectification.G1_2AffineSingleChildSelectorCriterion20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

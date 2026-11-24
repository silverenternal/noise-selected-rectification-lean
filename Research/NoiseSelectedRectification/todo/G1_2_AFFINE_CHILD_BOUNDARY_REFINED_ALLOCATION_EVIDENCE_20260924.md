# G1-2 affine child-boundary-refined allocation evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924.lean`

## Evidence status

Focused Lean replay passed.

## Intended kernel checks

```sh
lake env lean Research/NoiseSelectedRectification/G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924.lean
```

Result: exit code `0`.

Printed axiom dependencies for all selected exports are exactly:

```text
propext
Classical.choice
Quot.sound
```

No `sorryAx` occurs.

Expected substantive exports:

- `affineChildBoundaryRefinedAnchored`
- `affineChildBoundaryRefinedFloor`
- `affineChildBoundaryRefinedAllocation`
- `measure_zeroFibre_eq_tsum_affineChildBoundaryImage`
- `refined_slice_image_subset_literal_canonicalChild`
- `refined_hasAffineSingleCanonicalChildSelector`
- `exists_refined_anchoredCanonicalSliceBridge`

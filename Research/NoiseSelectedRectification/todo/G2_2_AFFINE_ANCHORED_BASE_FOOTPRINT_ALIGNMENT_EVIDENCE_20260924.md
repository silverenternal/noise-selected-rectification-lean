# G2-2 affine anchored base-footprint alignment evidence (2026-09-24)

## Artifact

`G2_2AffineAnchoredBaseFootprintAlignment20260924.lean` exports:

- `AffineAnchoredBaseFootprintAlignment`, containing the exact image-incidence
  and union-domain injectivity data absent from the allocation structure;
- `canonicalOwnedBaseFootprint_subset_anchoredTangentCell_iff_image_subset`;
- `AffineAnchoredBaseFootprintAlignment.footprint_subset_tangentCell`.

The equivalence composes with the pre-existing exact theorem
`canonicalOwnedPhysicalBase_eq_slice_image`; it does not add an assumed image
equality under another name.

## Verification

```text
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineAnchoredBaseFootprintAlignment20260924.lean
```

completed with exit code `0`.  Both theorem declarations report exactly

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorry`, custom axiom, or opaque source in the artifact.
The root integrator registered the module and its focused Lake target build
completed with exit code `0`.

## Next exact producers

For a concrete selected square and anchored label `i`, establish:

1. the same-centre footprint-image containment in
   `canonicalOwnedPhysicalBase (ambientCell i)`;
2. injectivity of the metric actual-zero-slice map on the footprint/tangent
   union, normally from a retained common inverse-chart window.

Only after these can producer (1) be claimed unconditionally for that cell.

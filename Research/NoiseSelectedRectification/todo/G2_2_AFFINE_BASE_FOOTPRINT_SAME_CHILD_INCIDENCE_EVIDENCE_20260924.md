# G2-2 affine base-footprint same-child incidence evidence (2026-09-24)

## Artifact

`G2_2AffineBaseFootprintSameChildIncidence20260924.lean` exports:

- `canonicalOwnedBaseFootprint_subset_affineJointCell_iff`;
- `canonicalOwnedBaseFootprint_subset_affineJointCell_of_tangent_of_image`.

Together they expose and construct the exact same-child incidence premise
from anchored tangent containment and same-centre actual-slice image
containment in the retained canonical child.

## Verification

Focused check:

```text
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineBaseFootprintSameChildIncidence20260924.lean
```

completed with exit code `0`.  Both exported declarations report exactly:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorry`, custom axiom, or opaque source in this artifact.  The
module is registered by the root integrator in `lakefile.lean` and the
trusted-boundary import graph.

## Remaining earliest producers

1. prove that the selected base footprint belongs to anchored tangent cell
   `i` for a literal selected/anchored cell identification;
2. prove that its exact same-centre actual-slice image belongs to one retained
   canonical child `k`;
3. separately prove the measure/Jacobian statement needed to turn this set
   incidence into the unweighted area comparison.

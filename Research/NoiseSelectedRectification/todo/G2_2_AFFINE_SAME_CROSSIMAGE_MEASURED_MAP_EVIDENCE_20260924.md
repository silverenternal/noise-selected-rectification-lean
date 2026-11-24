# G2-2 affine same-cross-image measured-map evidence (2026-09-24)

## Artifacts

* Blueprint: `G2_2_AFFINE_SAME_CROSSIMAGE_MEASURED_MAP_BLUEPRINT_20260924.md`
* Lean: `G2_2AffineSameCrossImageMeasuredMap20260924.lean`
* Semantic audit: `G2_2_AFFINE_SAME_CROSSIMAGE_MEASURED_MAP_AUDIT_20260924.md`

## Focused kernel replay

From repository root:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineSameCrossImageMeasuredMap20260924.lean
```

Result: `passed` on 2026-09-24.

The embedded `#print axioms` audit reports for both declarations only:

```text
[propext, Classical.choice, Quot.sound]
```

No `sorry`, custom axiom, or opaque proof boundary is introduced.

## Proved declarations

* `aemeasurable_actualZeroSlice_restrict_baseFootprint_of_subset_affineJointCell`
* `actualZeroSlice_image_baseFootprint_subset_same_affineJointImage`
* `volume_baseFootprint_le_same_affineJointImage_of_map_le`

## Promotion boundary

The root integrator registered this file in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  The unweighted area comparison remains
blocked exactly as recorded in the audit; registration does not promote that
downstream premise.

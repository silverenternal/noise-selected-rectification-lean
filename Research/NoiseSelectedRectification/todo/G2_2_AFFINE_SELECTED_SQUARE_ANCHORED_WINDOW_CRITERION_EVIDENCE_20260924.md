# G2-2 selected-square / anchored-window criterion evidence (2026-09-24)

## Artifact

`G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.lean` exports:

* `affineAnchoredCenterStratum`;
* `AffineAnchoredCommonInverseNeighborhoodWindow` and its closed-ball
  constructor;
* `exists_selectedSquare_fits_window`;
* the open-ambient-cell constructor for same-label physical-base containment;
* the common inverse/area-window constructor with Borel footprint;
* the same-cross-image area-certificate constructor under an explicit
  canonical slice bridge;
* `AffineSelectedSquareAnchoredWindowCriterion`;
* `footprint_frozen_subset`;
* `footprint_image_subset_physicalBase`;
* `toCommonWindowAlignment`;
* `footprint_subset_tangentCell`.

The final theorem is a concrete selected-square instance of the earlier
common-window consumer.  It closes the selected-footprint-to-anchored-tangent
containment once the two exact label-sensitive set facts are supplied.

## Focused verification

```text
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.lean
```

completed with exit code `0`.  The eight printed theorem audits report:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorry`, custom axiom, or opaque proof source in the artifact.
Registry insertion and global ledger promotion remain the root integrator's
responsibility.

## Remaining producer boundary

For a retained positive closed-ball inverse window and an open centred
anchored cell, both selected-chart-image containment and same-label physical
base containment are now constructed by shrinking one square.  The current
allocation API still discards the window and the provable open/centred fact
for label zero during packaging.  Union coverage cannot supply these facts
for every label.  This is now the exact typed boundary rather than an
unstructured map mismatch.

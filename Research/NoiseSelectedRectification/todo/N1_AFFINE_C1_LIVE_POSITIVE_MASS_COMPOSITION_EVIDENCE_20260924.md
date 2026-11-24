# N1 affine C1 live positive-mass composition evidence (2026-09-24)

Artifact:
`Research/NoiseSelectedRectification/N1AffineC1LivePositiveMassComposition20260924.lean`

Verified endpoints:

- `measurable_affineAlignedPhysicalWeight`;
- `lintegral_affineAlignedPhysicalWeight_cell_pos`;
- `affineCorrectedExplicitCellMeasure_univ_pos`;
- `affineLiveSelectedCellMeasure_univ_pos_of_subsetCOV`;
- `exists_halfRadius_liveNormalizedMeasureCOV_pos`.

The final endpoint preserves the same allocation, half-radius equality and
parent-cell containment from the earlier COV composition, and adds strict
positivity of both exact total masses on that returned witness.

Root focused replay passed for all five endpoints.  Every printed theorem
depends only on `propext`, `Classical.choice`, and `Quot.sound`, with no
`sorryAx` or project axiom.  Registration/full replay remains pending.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_scoped; registered`.

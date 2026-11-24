# N1 affine physical-to-selected map measurability evidence (2026-09-24)

Artifact:
`Research/NoiseSelectedRectification/N1AffinePhysicalToSelectedProductMeasurability20260924.lean`

Endpoint:
`measurable_affineAlignedPhysicalToSelectedProduct`.

Focused Lean replay and the registered target build both pass.  The printed
endpoint depends only on `propext`, `Classical.choice`, and `Quot.sound`, with
no `sorryAx` or project axiom.

The subsequent full trusted-boundary replay also passed after registration.

The theorem discharges the selected-map measurability premise of the live
normalized measure-COV closure for every aligned cell.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_scoped; registered`.

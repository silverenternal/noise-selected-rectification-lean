# N1 affine live normalized measure-COV closure evidence (2026-09-24)

Artifact:
`Research/NoiseSelectedRectification/N1AffineLiveNormalizedMeasureCOVClosure20260924.lean`

Static endpoints:

- `affineCorrectedExplicitCellMeasure_apply_selectedPreimage`;
- `affineLiveSelectedCellMeasure_apply`;
- `hasSubsetCOV_and_map_normalized_correctedExplicit_eq_liveSelected`.

The final endpoint produces both the all-measurable-subset COV certificate and
the exact normalized live-selected pushforward under the unchanged parent
hypotheses.

The first root focused replay reduced the two measure-apply bridges to exact
set integrals and reported only the expected intersection-order mismatches:
`preimage S ∩ P.cell` versus `P.cell ∩ preimage S`, and `S ∩ selectedCell`
versus `selectedCell ∩ S`.  Both were repaired statically with `inter_comm`;
no object, statement, or mathematical premise changed.

Root focused replay after the intersection-order repair exited successfully.
All three printed endpoints report only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.  Status: `focused passed; registered`.

The module is now registered, and the subsequent full trusted-boundary replay
passed with only the same standard axiom whitelist.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_conditional; registered`.

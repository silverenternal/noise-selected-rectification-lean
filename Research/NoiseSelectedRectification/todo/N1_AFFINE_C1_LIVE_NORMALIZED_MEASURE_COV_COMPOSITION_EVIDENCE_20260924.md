# N1 affine C1 live normalized measure-COV composition evidence (2026-09-24)

Artifact:
`Research/NoiseSelectedRectification/N1AffineC1LiveNormalizedMeasureCOVComposition20260924.lean`

Endpoint:
`AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_liveNormalizedMeasureCOV`.

The registered target build completed successfully with 8,994 jobs.  The
printed endpoint depends only on `propext`, `Classical.choice`, and
`Quot.sound`, with no `sorryAx` or project axiom.

After build-root and trusted-boundary registration, the full
`scripts/check_nsr_trusted_boundary.sh` replay passed: no source `sorry`,
custom axiom, or opaque declaration was found, and all reported axioms belong
to the standard whitelist.

The theorem returns one half-radius refined C1 cell, preserves the allocation
package, records containment in the parent cell, and proves on that exact
refinement both the measurable-subset COV certificate and the normalized live
selected pushforward identity.  It assumes `0 < epsilon`; it makes no
probability-measure claim without a positive finite common-mass theorem.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_scoped; registered`.

# N1 image pullback measure evidence (2026-09-13)

Artifact: `P2N1ImagePullbackMeasure.lean`.

Focused verification from Lake root:

```text
lake env lean Research/NoiseSelectedRectification/P2N1ImagePullbackMeasure.lean
'VPSP.P2N1ImagePullbackMeasure.imagePullbackMeasure_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
```

SHA-256 is recorded from the checked source in the worktree. The theorem uses `Measure.comap_apply` with `MeasurableEmbedding.measurableSet_image'`, and proves for measurable `C`:
`imagePullbackMeasure f μ C = μ (f '' C)`.

This is a genuine source measure construction. It does not prove equality with `withDensity J μ`; that remains the nonlinear area-formula obligation.

## Integrated ambient-domain bridge

The extended module proves `continuousOn_restrict_imagePullback_apply` and
`ambientImageMeasure_apply`. These derive the required measurable embedding
from continuity, injectivity on a Borel domain, and Polish/Borel structures.
The latter evaluates the measure pushed back onto the ambient source:
`ambientImageMeasure f s μ B = μ (f '' B)` for measurable `B ⊆ s`.
This removes the subtype-versus-ambient domain mismatch with `withDensity`.

The integrating agent added explicit axiom checks for both new theorems and
ran `lake build Research.NoiseSelectedRectification.P2N1ImagePullbackMeasure`
to terminal exit 0 (session 85536). Log:
`/tmp/nsr-image-pullback-build-20260913.log`. All three declarations use only
`propext`, `Classical.choice`, `Quot.sound`.
Final source SHA-256:
`e9e9a43d4626f1843e086bf0dd67db9b224a2daa9219bda878b921a6b874e226`.

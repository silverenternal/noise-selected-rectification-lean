# G2-3 unit-BL / weak-topology interface evidence (2026-09-13)

Status: **passed supporting interface**; G2-3 remains **in_progress**.

Blueprint: `todo/G2_3_BL_WEAK_TOPOLOGY_BLUEPRINT_20260913.md`.
Source: `P2BoundedLipschitzWeakTopology.lean`.
Log: `todo/G2_3_BL_WEAK_TOPOLOGY_CHECK_20260913.log`.

From the repository root, the focused command

```sh
lake env lean Research/NoiseSelectedRectification/P2BoundedLipschitzWeakTopology.lean
```

returned exit code 0. The three exported declarations print only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` or user axiom occurs.

## Checked result

- `exists_positive_unit_normalization`: a bounded Lipschitz test divided by
  `M = ‖f‖∞ + L + 1` has norm at most one and Lipschitz constant at most one.
- `probabilityMeasure_tendsto_of_boundedLipschitzConverges`: project unit-BL
  integral convergence implies Mathlib weak probability-measure convergence.
- `probabilityMeasure_tendsto_iff_boundedLipschitzConverges`: also proves the
  converse, establishing equivalence on the project's positive-noise filter.

This applies on any pseudometric Borel space, without a nonempty-space,
compactness, separability, or tightness assumption. The laws are explicitly
`ProbabilityMeasure`; the positive-noise filter is countably generated, as
required by Mathlib's Portmanteau theorem.

## Remaining upstream boundary

The interface can reinterpret a completed BL posterior theorem, including the
conditional theorem in `P2NSRSRescaledPosteriorKernel.lean`, after packaging
probability laws. It does not prove the rescaled evidence/numerator limits,
construct the general selected probability law, identify its intrinsic density,
or supply the missing physical-cell `G_q` budget. Consequently no general
NSR-S posterior result and no G2 gate is promoted by this file.

# R7 conventional uniform escape target — stages 03→05 evidence

## Stage 03 kernel evidence

`R7UniformEscapeTargetMiddleware20260924.lean` proves:

- `integral_uniformEscapeTargetDensity_eq_one`;
- `uniformEscapeTargetProbabilityDensityCertificate`;
- `fullEscapeReferenceProbabilityDensityCertificate`;
- `escapeProjected_physicalPosterior_eq_realDensityMeasure`;
- `fullEscapeReferenceDensity_toReal_eq_half_sourceQL_of_scalar_root`;
- `tendsto_criticalEscapeH_mul_atTop_one`;
- `fullToUniformSetwiseTV_eq_densityTV`;
- `actualFullToUniformSetwiseTV_eq_densityTV`.

Focused replay:

```text
lake env lean \
  Research/NoiseSelectedRectification/R7UniformEscapeTargetMiddleware20260924.lean
```

passed.  Every printed theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorry` or custom axiom.

## Stage 04 integration boundary

The root integrator registered the source in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`, synchronized the global control documents,
and ran its focused Lake target build successfully.

## Stage 05 disposition

The reference, target normalization, actual-pushforward identification, and
conventional setwise-TV identity are **passed**.  The manuscript uniform
limit is **not passed**: its remaining producer is the scalar analytic
statement recorded in
`R7_UNIFORM_ESCAPE_TARGET_LIMIT_BLOCKER_20260924.md`.

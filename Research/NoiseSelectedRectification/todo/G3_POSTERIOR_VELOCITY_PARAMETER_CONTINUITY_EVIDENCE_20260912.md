# G3 local atom evidence — posterior velocity parameter continuity

Date: 2026-09-12

## Artifact and command

Artifact: `RadialTwistPosteriorVelocityParameterContinuity.lean`.

From repository root:

```text
lake env lean Research/NoiseSelectedRectification/RadialTwistPosteriorVelocityParameterContinuity.lean -o /tmp/g3vel.olean
```

Result: exit code 0. The file prints axioms for all four declarations; each
uses only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` occurs.

## Checked declarations

- `continuousAt_inverse_parameterizedPosteriorDenominator`
- `parameterizedPosteriorVelocity_continuousAt`
- `parameterizedPosteriorVelocity_continuousOn_physical`
- `parameterizedPosteriorVelocity_continuousOn_cylinder`

## Scope boundary

The atom certifies parameter continuity at fixed positive noise and strictly
preterminal time. It supplies a Borel/continuity input for later arguments,
but does not discharge G3-1/G3-2: no global time-dependent posterior curve,
compact-time convergence, weak derivative, source/divergence identification,
or regular Lagrangian flow is proved here.

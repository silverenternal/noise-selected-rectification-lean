# G3 local atom evidence — fixed-refresh time-product integrability

The existing file `RadialTwistRLFTimeIntegrability.lean` verifies the bounded
local atom specified in `G3_FIXED_REFRESH_TIME_INTEGRABILITY_BLUEPRINT.md`.

## Result

For `0 < κ`, `0 < c < 1`, and `0 ≤ T < 1`, Lean proves continuity of the
clamped posterior velocity and its `MemLp 2` and `Integrable` bounds on
`TimeGaussianMeasure T`. The proof explicitly identifies the clamped field
with the physical quotient almost everywhere on the restricted product strip.

## Reproduction

Command (exit code 0):

```text
lake env lean Research/NoiseSelectedRectification/RadialTwistRLFTimeIntegrability.lean \\
  -o /tmp/RadialTwistRLFTimeIntegrability.olean
```

The command reports for all four declarations only:

```text
propext, Classical.choice, Quot.sound
```

No `sorryAx` appears.

## Boundary

This is fixed-refresh compact-time integrability. It does not establish joint
zero-refresh compactness, a weak derivative/source identity, a continuity
equation, a regular Lagrangian flow, or any G3/G4 global theorem. G3-1 and
G3-2 therefore remain `blocked` in the execution ledger.


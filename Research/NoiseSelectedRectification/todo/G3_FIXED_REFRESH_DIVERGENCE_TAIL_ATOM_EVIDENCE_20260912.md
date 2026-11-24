# G3 fixed-refresh divergence-tail atom evidence

## Verification

Command (from repository root):

```text
lake env lean Research/NoiseSelectedRectification/RadialTwistPosteriorFixedRefreshDerivativeTail.lean -o /tmp/rt_derivtail.olean
```

Result: exit code `0`.

The file checks measurability of `posteriorVelocityCoordinateDivergence`, the
pointwise bound by twice the coordinate Fréchet derivative, and transfer of
local `L²` and standard-Gaussian integrability on closed balls.  The existential
closed-ball bounds are also checked.

Kernel report lists only `propext`, `Classical.choice`, and `Quot.sound`; no
`sorryAx` occurs.

## Status

`supporting atom` for G3.  It does not discharge the global derivative,
source/divergence identification, or uniform compact-time limit obligations;
G3-1 and G3-2 remain blocked.
# Additional local-integrability atom (verified 2026-09-13)

The file `RadialTwistPosteriorFixedRefreshDivergenceLocalIntegrable.lean`
adds the compact-ball consequence
`posteriorVelocityCoordinateDivergence_integrable_closedBall`: the existing
certified `L²` bound is lowered to `L¹` using
`memLp_one_iff_integrable`.  This is a fixed-refresh local atom only; it does
not establish a global posterior curve, a zero-refresh limit, or the weak PDE.

Verification from the Lake root:

```text
lake env lean Research/NoiseSelectedRectification/RadialTwistPosteriorFixedRefreshDivergenceLocalIntegrable.lean
```

The command succeeds and reports only the allowed axioms
`propext`, `Classical.choice`, and `Quot.sound`.
Source SHA-256: `eaf6a066201db6396dba1046f49b29ee75c86bc4640604c1e174e28d73e77bae`.

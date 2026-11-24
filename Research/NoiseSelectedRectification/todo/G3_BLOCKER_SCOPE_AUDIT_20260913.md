# G3 blocked-scope audit (2026-09-13)

The claimed supporting atom was rechecked directly:

```text
lake env lean Research/NoiseSelectedRectification/RadialTwistPosteriorFixedRefreshDivergenceLocalIntegrable.lean -o /tmp/g3audit.olean
```

The command succeeds.  The declaration
`posteriorVelocityCoordinateDivergence_integrable_closedBall` depends only on
`propext`, `Classical.choice`, and `Quot.sound`; source SHA-256 is
`eaf6a066201db6396dba1046f49b29ee75c86bc4640604c1e174e28d73e77bae`.

Its hypotheses and conclusion are restricted to fixed refresh parameters and
a compact Gaussian ball.  It supplies neither a global posterior curve nor
uniform compact-time bounds, weak derivative/source identification, or a
zero-refresh limit.  Therefore G3-1 and G3-2 remain correctly `blocked`; the
block is not caused by a failed local Lean atom or an unverified axiom.

# G3 local atom blueprint — fixed-refresh time-product integrability

## Scope

Prove a compact-preterminal, fixed-refresh supporting atom for the G3 route:
the explicit posterior velocity is continuous after clamping time to `[0,T]`,
belongs to `L²` on the finite time × Gaussian observation product, and is
therefore `L¹`/Bochner integrable.  The atom is parameterized by
`0 < κ`, `0 < c < 1`, and `0 ≤ T < 1`.

## Intended declarations

* `continuous_clampedPosteriorVelocity`;
* `clampedPosteriorVelocity_memLp_two_timeGaussian`;
* `posteriorVelocity_memLp_two_timeGaussian`;
* `posteriorVelocity_integrable_timeGaussian`.

## Dependency boundary

The proof uses the existing fixed-refresh affine CM4 bound and finite Gaussian
moments. It supplies no spatial weak derivative, Gaussian divergence estimate,
compression bound, zero-refresh limit, posterior curve, or PDE theorem. Thus it
is supporting evidence only and cannot change G3-1/G3-2 from `blocked`.

## Verification command

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/RadialTwistRLFTimeIntegrability.lean \\
  -o /tmp/RadialTwistRLFTimeIntegrability.olean
```


# Fixed-refresh space--time `L²` gate

## Scope closed

`RadialTwistRLFTimeIntegrability.lean` proves, for each fixed
`κ > 0`, `0 < c < 1`, and `0 ≤ T < 1`, that the actual full posterior quotient
belongs to

\[
L^2\bigl((\lambda\!\restriction[0,T])\otimes\gamma;\mathbb R^2\bigr),
\]

where `γ` is the repository's reference standard Gaussian measure.  It also
derives ordinary product-measure Bochner integrability.  The proof uses the
CM4 affine bound selected once for the entire compact strip, and joint
continuity only to construct a continuous time-clamped extension.  The clamp
equals the physical field on the restricted product measure, so the result is
not an integration of unrelated fixed-time representatives.

## Exact Lean deliverables

- `continuous_clampedPosteriorVelocity`
- `affine_majorant_memLp_two_timeGaussian`
- `clampedPosteriorVelocity_memLp_two_timeGaussian`
- `posteriorVelocity_memLp_two_timeGaussian`
- `posteriorVelocity_integrable_timeGaussian`

The direct compiler check

```bash
lake env lean Research/NoiseSelectedRectification/RadialTwistRLFTimeIntegrability.lean
```

passes and the printed dependency boundary contains only `propext`,
`Classical.choice`, and `Quot.sound`; this module has no `axiom`, `opaque`, or
`sorry` declaration.

## Boundary remaining

This is an integrability gate, not an RLF theorem.  It does **not** establish
Sobolev/BV regularity in space, Gaussian divergence control, a compression
bound, uniqueness of characteristics, or a regular Lagrangian flow.  It also
does not identify the product `L²` statement with a formal Bochner
`L¹_t(L²_γ)` object; such an identification requires a separately formalized
Fubini/Bochner-space interface.

The module is intentionally not in `lakefile.lean` or the aggregate trust
script, because this task was scoped not to modify either.  Consequently
`lake build Research.NoiseSelectedRectification.RadialTwistRLFTimeIntegrability`
is not an available Lake target until its parent integration task registers
the module; the direct Lean compiler check above is the completed local build.

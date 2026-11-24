# N1 affine core relative-ball monotonicity (2026-09-26)

## Verified Lean atom

`N1AffineCoreRelativeBallMonotonicity20260926.lean` closes the radius
bookkeeping interface left by the relative-ball middleware:

- `ball_inter_zeroFibre_subset_relativeInteriorCore_of_le` transfers a
  relative-core open-ball certificate to every smaller positive radius;
- `closedBall_half_inter_zeroFibre_subset_relativeInteriorCore` extracts a
  closed half-radius ball from every core point.

The latter is the exact open-to-closed shrink needed by compact-cell consumers.

## Scope boundary

The statements remain relative to the literal zero fibre. They do not infer
ambient tube containment, Hausdorff/coarea transport, or physical image
identification. Those remain separate N1/N2 caller gates.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCoreRelativeBallMonotonicity20260926.lean
```

Passed with no `sorryAx`; printed axioms are only `propext`,
`Classical.choice`, and `Quot.sound`. The module is registered in `lakefile.lean`
and imported by `scripts/NSRTrustedBoundary.lean`.

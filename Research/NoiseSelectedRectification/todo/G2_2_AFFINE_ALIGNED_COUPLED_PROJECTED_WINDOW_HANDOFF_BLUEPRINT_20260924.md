# G2-2 affine aligned coupled/projected-window handoff blueprint (2026-09-24)

Status: `passed` after focused kernel replay.

## Human statement

For the same aligned package `P`, the normal centre used by the literal
cylinder projection is zero because its anchored centre lies in the exact
zero fibre.  In the one-dimensional affine normal range,

```text
‖a‖² = (lineToScalar (a : Line))².
```

Consequently the scalar Gaussian factor used by
`G2_2AffineAlignedCoupledEnvelopeMiddleware20260924` equals the intrinsic
centred Gaussian factor used by
`G2_2AffineAlignedNormalWindowIntegral20260924`.  Hence the coupled
middleware's scaled envelope is exactly

```text
(alignedEnvelopeBaseScale P)⁻¹ * intrinsicEnvelope P.
```

Applying the existing constant-rescaling theorem yields a finite integral
bound on the exact projected `alignedNormalWindow P` used by the cylinder.

## Dependency direction

This handoff imports both completed producer modules.  Neither producer
imports the handoff, so no cycle is introduced.

## Atomic proof skeleton

1. Rewrite zero-fibre membership of the anchored centre as residual zero.
2. Deduce `forward centre = 0` from the literal affine target `0`.
3. Use linearity of `derivativeRangeProjection` to prove the projected normal
   centre is zero.
4. Express every `Line` value as `scalarToLine (lineToScalar y)` and calculate
   its Euclidean norm.
5. Rewrite both Gaussian exponents to prove pointwise equality of envelopes.
6. Rewrite the scaled coupled envelope using that equality.
7. Apply
   `lintegral_const_mul_affineAlignedNormalEnvelope_alignedNormalWindow_le`
   with the reciprocal retained scale.

## Implemented boundary

The exact cylinder window is the projection-defined `alignedNormalWindow P`.
The separate ball `affineAlignedCoupledNormalWindow P` is not substituted for
it.  Unless a further theorem proves equality or inclusion, the ball remains
a side calculation only.  This handoff succeeds through envelope equality and
the already proved projected-window rescaling bound.

The attempted separate-ball inclusion was not retained: it needs additional
selected-chart/global-coordinate expansion and is unnecessary for the exact
projected-window integral theorem proved here.


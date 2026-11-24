# G2-2 affine aligned live-density determinant envelope blueprint (2026-09-24)

## Exact target

Work with the literal `AffineAlignedFirstNormalTubeCell P`, its anchored
centre, the exact `euclideanRankSelectedProductDerivativeEquiv` selected
there, and `affineAlignedLiveInverseCOVDensity P prior epsilon`.  No raw or
global seed is substituted.

The first atom bounds the live Euclidean density at each ambient coordinate
by

```text
ofReal |det D(localInverse after selectedDerivativeEquiv)|
  * ofReal prior.normalizingConstant.
```

The second atom pulls this estimate through the literal frozen-Haar density.
Given a pointwise bound `det <= H` at the exact ambient preimage of each
normal/tangent point, it produces a constant product envelope on the exact
projected normal window used by the aligned cylinder.  Its tangent factor is
`alignedEnvelopeBaseScale P`, hence is bounded by the retained coefficient
`P.R.c 0`; its normal factor contains the reciprocal scale and has finite
integral because the projected window is contained in a finite ball.

## Dependencies

* `G2_2AffineAlignedPhysicalInverseCOV20260924`: literal live density.
* `G2_2FrozenHaarGaussianDensityMatch20260923`: literal frozen-Haar pullback.
* `G2_2AffineAlignedCoupledEnvelopeMiddleware20260924`: positive finite
  retained base scale.
* `G2_2AffineAlignedNormalWindowIntegral20260924`: measurability and finite
  volume control for the literal projected normal window.

## Atomic proof skeleton

1. Prove `gaussianWeight <= 1` from its negative squared exponent.
2. Use the existing positive-noise theorem
   `residualGaussianLikelihood_nonneg_le_one`.
3. Use positivity of the determinant absolute value and prior constant to
   bound the real product, then lift the inequality with `ENNReal.ofReal`.
4. Unfold `frozenHaarPulledProductDensity`; multiply the Euclidean bound by
   the exact `linearProductHaarFactor`.
5. Given `H < top` and the exact preimage determinant bound, define the total
   constant `haarFactor * H * ofReal prior.normalizingConstant`.
6. Split that constant as a reciprocal retained scale in the normal factor
   and `alignedEnvelopeBaseScale P` in the tangent factor.
7. Bound the normal integral by constant times the finite certified volume
   of the literal projected window.

## Failure gate

Without a bound on the derivative determinant of the selected `localInverse`
at the literal preimages, the conclusion is false at the interface level:
the definition permits an arbitrarily large determinant factor, while
Gaussian and likelihood bounds only remove factors bounded by one.  The
global raw affine inverse cannot fill this premise unless an equality of
local inverses and their derivatives is proved on the same selected window.

The result therefore records the determinant bound explicitly.  It must not
be advertised as an unconditional comparison with `affineCoupledDensity`.

## Scope

This node proves analytic middleware and identifies the next exact typed
obligation.  It does not prove a raw/live density equality, a global chart
identification, posterior asymptotics, coarea, tail control, or publication
priority.

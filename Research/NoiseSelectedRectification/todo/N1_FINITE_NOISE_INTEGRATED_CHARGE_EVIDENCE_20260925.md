# N1 finite-noise integrated principal-charge evidence (second stage)

Scope: second-stage N1/G2 only.  QTDS, the rejected/transferred JMAA
manuscript, R4, and R7 are not inputs and do not count toward this result.

## Lean artifact

`N1GenericFiniteNoiseIntegratedCharge20260925.lean`

The module proves three literal-interface facts on the same strengthened
inverse rectangle used by
`haar_mul_norm_rescaledIntegrand_le_principalCharge_of_strengthenedGeometry`:

1. `continuousAt_actualRawMultiplier_of_strengthenedGeometry` derives
   continuity of the actual inverse-chart determinant/prior multiplier at
   every point of that rectangle.
2. `aestronglyMeasurable_normalSection` derives strong measurability of each
   fixed-tangent finite-noise normal section.  It uses the same chart,
   radius, raw residual, multiplier, and Lebesgue/Haar coordinate.
3. `integral_haar_mul_norm_rescaledIntegrand_le_principalCharge` integrates
   the pointwise bound over the complete derivative-range normal coordinate:

   ```text
   integral_u haar * ‖finiteNoiseIntegrand(u,t)‖
     ≤ Crel * principalChargeDensity(t)
         * (2*pi)^(normalRank(x)/2).
   ```
4. `lintegral_normalSection_le_factor_mul_principalCharge` expresses the
   same estimate in `ℝ≥0∞`, with right side literally
   `integratedFiniteNoiseFactor * actualZeroSlicePrincipalChargeIntegrand`.
5. `finiteNoiseCellMass_le_mul_principalCharge` integrates over the same
   measurable tangent cell and Hausdorff measure.  A finite uniform bound
   `integratedFiniteNoiseFactor ≤ C` yields exactly
   `finiteNoiseCellMass ≤ C * allocated principal charge`.

The last factor is obtained from the existing exact finite-dimensional
standard-Gaussian integral `P2LinearNormalGaussianMass.integral_standardGaussian`.
No new envelope, compact supremum, chart, radius, measure, or index is added.

The theorem is pointwise for every tangent `t` in the literal closed tangent
ball whose actual zero slice lies in the owner stratum. The module also
defines the literal iterated `finiteNoiseCellMass` and proves
`finiteNoiseCellMass_le_mul_principalCharge`: on any measurable owned tangent
cell, a finite uniform bound for the displayed factor gives exactly that
factor times the matching principal charge. The remaining edge is precise:
retain strengthened geometry and a pivot choice on every allocated cell,
then derive one finite uniform bound across the allocation (or absorb the
factor into a promoted density) before instantiating the existing consumer.

## Focused verification

Run from the repository root:

```bash
lake env lean Research/NoiseSelectedRectification/N1GenericFiniteNoiseIntegratedCharge20260925.lean
```

Result: exit code `0`.

Printed trusted boundary for all three integration theorems:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx`.

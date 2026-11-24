# N1 energy-safe finite-noise factor evidence (2026-09-25)

Scope: second-stage N1/G2 only.

## Audit result

The original `integratedFiniteNoiseFactor` cannot be given a uniform bound
from the existing intrinsic `G_q` budget by its displayed formula.  Its
relative-Gaussian estimate contains

```text
exp ((||x|| + rho(x))^2 / 2),
```

whereas the promoted `G_q` bracket contains only reciprocal-radius and
Taylor/Cramer polynomial penalties.  Moreover, finiteness of the `G_q`
integral is an `L1` statement and does not imply an `L-infinity` bound for a
separate centre factor.  The scalar obstruction is kernel checked in
`N1IntegratedFiniteNoiseEnergyFactorObstruction20260925.lean`.

This exponential is an artefact of discarding the lower Gaussian energy.
It is removed rather than added to a second envelope.

## Energy-safe replacement

`N1EnergySafeGaussianComparison20260925.lean` proves that if `z,z0` lie in
the same ball of radius `eta`, with

```text
eta <= 1,   eta * (||x|| + 1) <= 1,
```

then

```text
||z0||^2 - ||z||^2 <= 4
gaussianWeight z <= exp 2 * gaussianWeight z0.
```

`N1EnergySafeRelativeNormalMultiplier20260925.lean` defines the physical
radius

```text
min (derivativeStrengthenedRadius / 2)
    (min 1 (||x|| + 1)^(-1))
```

and proves all of the following on the literal same rectangle:

- existence while retaining chart target membership, germ agreement, C1
  regularity, integrability and the weighted limit;
- forgetting to the old derivative-strengthened geometry;
- a relative multiplier bound with `exp 2` in place of the centre-energy
  exponential;
- the corresponding pointwise principal-charge domination.

`N1EnergySafeIntegratedFiniteNoiseCharge20260925.lean` integrates that
pointwise bound in the literal normal coordinate and then over the literal
tangent cell.  Its cell theorem consumes
`HasEnergySafeStrengthenedInverseRectangleGeometry` directly.

`N1JointEnergySafeCertifiedAllocation20260925.lean` retains the genuine
physical-image energy-safe property for every cell.  Numerical bounds on
the coordinate radius alone are not used as a substitute for this property.

`N1EnergySafeCertifiedAllocationFiniteNoiseProducer20260925.lean` composes
the joint allocation, exact owner/principal cells and the energy-safe cell
integration theorem into the existing
`HasSameAllocationFiniteNoiseCellBound` consumer interface.

## Remaining polynomial gate

After removing the exponential, the old independent upper/lower determinant
estimates still introduce powers of

```text
M = ||Df(x)|| + sigma(x)/2 + 1.
```

The intrinsic `G_q` bracket has no `||Df(x)||` term and the current
assumptions do not state a pointwise bound of `M` by the Taylor/Cramer
fields.  Therefore this displayed `M` factor must not be claimed absorbed by
`G_q`.

The correct route is relative determinant perturbation.  Two full-coordinate
derivatives in the same strengthened ball differ by at most `sigma(x)` and
the reference derivative has lower scale `sigma(x)/4`; hence a direct
relative norm-determinant argument gives a dimension-only factor (for
example `5^d`) without `M`.  The analogous forward/frozen canonical-normal
comparison must also be made relative before the reduced factor is declared
uniform.  Until both callers are kernel checked, the reduced uniform-factor
gate remains open.

All completed theorems listed above use only `propext`, `Classical.choice`
and `Quot.sound`; none uses `sorryAx`.

# N1 affine explicit physical normalizer blueprint (2026-09-24)

## Objective

Normalize the already registered literal physical weight

```text
affineExplicitFibrewisePhysicalWeight q z
```

against ambient `volume` on the whole affine physical plane.  No live
selected inverse-COV density or alternate Gaussian is admitted.

## Exact objects

For the same fixed centre `q`, define

```text
Z(q) = ∫⁻ z, affineExplicitFibrewisePhysicalWeight q z ∂volume
```

and the normalized density and measure

```text
rho_q(z) = affineExplicitFibrewisePhysicalWeight q z / Z(q)
P_q = volume.withDensity rho_q.
```

The coordinate comparison must use the existing global inverse
`affineExplicitProductChartInv q`, its proved measure-preservation, and the
same `affineCoupledDensity` already present in the definition of the physical
weight.

## Proof chain

1. Prove exact whole-plane COV:
   `Z(q)` equals the full product-volume integral of
   `affineCoupledDensity p.1 p.2`.
2. Prove strict positivity because the coupled density is strictly positive
   at every coordinate point and product Lebesgue volume is nonzero.
3. Import the registered rate-`1/4` separable-envelope result to prove
   `Z(q) < ∞`.
4. Record `Z(q) ≠ 0` and `Z(q) ≠ ∞` as the algebraic normalization
   certificates.
5. Prove measurability of `rho_q`, calculate its full `lintegral` as one,
   and hence prove `P_q univ = 1` and
   `IsProbabilityMeasure P_q`.

## Exact-mass strengthening

After the positive-finite package is closed, use Tonelli and translation
invariance in the normal variable.  For every fixed `t`, translation
`a ↦ a+t` turns

```text
exp (-((a+t)^2+t^2))
```

into the product of two literal `exp (-x^2)` factors.  The determinant-one
shear is therefore implemented fibrewise without introducing another
coordinate measure.  Mathlib's Gaussian integral should then identify each
factor with `sqrt π`, giving

```text
Z(q) = ENNReal.ofReal π.
```

If the fibrewise translation/Tonelli API does not close literally, retain the
positive-finite probability package and record that exact transport statement
as the sole obstruction.

## Semantic boundary

This produces a canonical probability law for the explicit translated raw
affine weight on the full physical plane.  It does not identify this law with
the live selected inverse-COV posterior, a canonical-region restriction, or
the generic NSR-S posterior.

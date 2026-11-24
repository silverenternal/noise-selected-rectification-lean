# N1 affine coupled cross-covariance semantic audit (2026-09-24)

## Status

`passed_scoped` by focused kernel replay; registration and aggregate replay
are pending.

## Literal objects

- Law: exactly `affineNormalizedCoupledMeasure`.
- Coordinates: exactly `a=p.1` and `t=p.2`.
- Producer map: exactly the registered shear `(a,t) ↦ (a+t,t)`.
- Target: exactly the registered product of two `gaussianReal 0 (1/2)` laws.

## Integrability audit

The draft does not manipulate expectations before establishing integrability.
It obtains `MemLp id 2` for each Gaussian factor, lifts those witnesses to the
two product projections, forms `x-t` in `L²`, and transports both `x-t` and
`t` back through the exact shear. Thus `a,t ∈ L²`; their individual `L¹`
integrability and the `L¹` integrability of `a*t` follow from the checked
`MemLp` API.

## Covariance audit

On the product law, `Cov(x,t)=0` is supplied by Mathlib's product-measure
covariance theorem. The second factor has variance `1/2` by the Gaussian
variance theorem. Bilinearity therefore gives

```text
Cov(x-t,t) = 0 - 1/2.
```

The covariance map theorem transports this exact identity back to `(a,t)`.
The two zero means are separately transported with Bochner `integral_map`.
Only after those steps does `covariance_eq_sub` identify covariance with the
mixed moment.

## Boundary

This is a checked statement only about the second-stage explicit normalized coupled
coordinate law. It does not identify a live selected posterior. No
independence of `a` and `t` is claimed; their nonzero covariance proves the
opposite for this Gaussian law.

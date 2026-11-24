# N1 affine coupled shear product-law semantic audit (2026-09-24)

## Status

`passed_scoped` by focused kernel replay.

## Literal-object checks

- Source is exactly `affineNormalizedCoupledMeasure`.
- Base measure is exactly `(volume : Measure ℝ).prod volume`.
- Source density is exactly `affineNormalizedCoupledDensity`, hence
  `affineCoupledDensity / ofReal pi`.
- Map is exactly `(a,t) ↦ (a+t,t)`.
- Target factors are each exactly `gaussianReal 0 (1/2)`.

## Algebra audit

The proof uses the registered pointwise factorization

```text
affineCoupledDensity a t
  = affineUnitGaussianDensity (a+t)
      * affineUnitGaussianDensity t
```

and proves `ofReal(sqrt pi)^2 = ofReal pi`. Thus division by the joint
normalizer splits into one `sqrt pi` normalizer for each factor. The factors
are then identified with the already checked second-coordinate density and
Mathlib's `gaussianPDF 0 (1/2)`.

## Transport audit

Mathlib's `measurePreserving_add_prod volume volume` supplies exact Lebesgue
preservation for the same shear. A local generic lemma transports a density
which is literally a composition through that map. `prod_withDensity` then
identifies the result with the product of the two Gaussian measures.

## Claim boundary

The checked theorem proves independence of `a+t` and `t`, not independence
of `a` and `t`. The inverse identity `a=(a+t)-t`
suggests covariance `-1/2`, but no moment or covariance theorem is claimed in
this module. The result concerns only the second-stage explicit normalized
coordinate law and does not identify any live selected posterior.

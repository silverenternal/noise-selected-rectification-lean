# N1 affine coupled shear product-law blueprint (2026-09-24)

## Objective

Prove a joint-law statement for the second-stage exact normalized coupled
coordinate measure. Under the determinant-one shear

```text
(a,t) ↦ (a+t,t),
```

the law must become the product of two centred Gaussians of variance `1/2`.
This joint pushforward, rather than the two previously proved marginals, is
the permitted source of any later independence or covariance calculation.

## Literal objects

Use exactly

```text
affineNormalizedCoupledMeasure
affineNormalizedCoupledDensity
affineCoupledDensity
(volume : Measure ℝ).prod volume
```

and the literal shear `fun p => (p.1 + p.2, p.2)`. The target factors are
both exactly `gaussianReal 0 (1/2)`.

## Atomic proof chain

1. Prove the shear is measurable and preserves `volume.prod volume`, using
   Mathlib's additive-product shear theorem.
2. Let `c = ofReal (sqrt pi)` and prove `c*c = ofReal pi`.
3. Rewrite the already checked `N(0,1/2)` density as
   `affineUnitGaussianDensity x / c`.
4. Use

   ```text
   affineCoupledDensity a t
     = affineUnitGaussianDensity (a+t)
         * affineUnitGaussianDensity t
   ```

   and `c*c = ofReal pi` to identify the normalized coupled density with the
   product of the two half-variance Gaussian densities after the shear.
5. Transport a density pulled back through a measurable map, then use the
   shear's exact base-measure preservation.
6. Apply `prod_withDensity` and `gaussianReal_of_var_ne_zero` to identify the
   target as the literal product Gaussian measure.

## Expected theorem

```text
Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure
  = (gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2)).
```

This proves that `a+t` and `t` are independent `N(0,1/2)` coordinates under
the coupled law. It does not say that `a` and `t` are independent.

## Downstream covariance

The inverse relation is `a = (a+t)-t`. Once the product pushforward is kernel
checked, a separate Bochner-integral atom may derive

```text
E[a] = E[t] = 0,
Var(a) = 1,
Var(t) = 1/2,
Cov(a,t) = -1/2.
```

Those moment identities are not declared proved by this blueprint alone.

## Failure gate

No independence conclusion may be inferred from the two marginal theorems.
The exact joint pushforward must replay in the kernel. No live selected
posterior, physical-cell restriction, or old-manuscript law may be substituted.

# Planar Mehler Kernel Blueprint

Fix `0 < c < 1`, write `s = 1-c²`, and let `ρ₂` denote the normalized
standard Gaussian density on `ℝ²`.

## Two normalizations

The Lebesgue transition density is

```text
pᶫ_c(x,y) = [2πs]⁻¹ exp(-|y-cx|² / [2s]).
```

Thus the OU step acts on a source measure `μ` by integrating `pᶫ_c(x,y)`
against `μ(dx)` and interpreting the result relative to `dy`.

The Gaussian-relative Mehler kernel is instead

```text
pᵞ_c(x,y) = pᶫ_c(x,y) / ρ₂(y).
```

It must be integrated relative to `γ₂(dy)`, not `dy`. The formal conversion
law is `pᵞ_c(x,y) ρ₂(y) = pᶫ_c(x,y)`. Keeping this law explicit prevents the
factor `ρ₂` from being silently dropped or counted twice.

## Compact lower-bound atom

For `radiusSquared x ≤ Rx` and `radiusSquared y ≤ Ry`, use

```text
|y-cx|² ≤ 2 (Ry + c² Rx).
```

This yields the strictly positive bound

```text
pᶫ_c(x,y) ≥ [2πs]⁻¹ exp(-(Ry+c²Rx)/s).
```

Since `ρ₂(y) ≤ (2π)⁻¹`, division gives a corresponding explicit lower bound
for `pᵞ_c`. These constants depend on `c`, `Rx`, and `Ry`.

## Boundary

This atom proves measurability, finiteness, strict positivity, the conversion
identity between the two normalizations, and compact pointwise lower bounds.
It does not prove normalization by integration, a full posterior quotient, or
numerator-derivative estimates. `OUPosteriorBoundaryLayer.lean` handles the
separate `(1-t)²c` posterior scaling and proves why these compact lower bounds
cannot be endpoint-uniform: any fixed off-diagonal kernel value collapses
super-polynomially. The correct local radius is `O(1-t)`, whose planar area
scale cancels the kernel height.

# R7 square-coordinate density factorization — evidence (2026-09-23)

## Scope

This evidence records the exact bridge from the completed finite-window R7
normal-coordinate COV to the already certified finite positive/negative
square-branch transport. It is intentionally a density-level result only.

## Formal artifact

`R7SquareCoordinateDensityFactorization20260923.lean` defines
`scalarPolynomialPhaseCoefficientSq`, `r7NormalScaleSq`,
`r7SourceSquareDensity`, and `r7TargetSquareDensity` and proves:

```lean
r7SourceDensity L beta J x y = r7SourceSquareDensity L beta J (x ^ 2) y
r7TargetDensity L beta J x u = r7TargetSquareDensity L beta J (x ^ 2) u
```

Both square-coordinate densities are jointly measurable for measurable `J`.
The source identity includes its parameter-dependent inverse normal-scale
window.

## Validation

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7SquareCoordinateDensityFactorization20260923.lean
```

Passed. The two exported factorization lemmas use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Remaining bridge

`R7FiniteWeightedTaggedSquareTransport20260923` transports one-dimensional
weights `w (x²)`. The new densities have the richer form `w (x², y)` or
`w (x², u)`. A product/slice lifting theorem remains necessary for the joint
finite-window map `(x,z) ↦ (x², sign x, z)`. This is not a completed
sign/square composition, physical-posterior identification, or TV result.

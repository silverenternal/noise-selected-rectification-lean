# R7 raw target square-fibre `ENNReal` evidence

Module: `R7TargetSquareFibreENNReal20260924.lean`.

The exported theorem
`lintegral_r7TargetSquareDensity_univ_eq_gaussianFactor` fixes `L`, `beta`,
and a square coordinate `t`, assumes
`0 < scalarPolynomialPhaseCoefficientSq beta t`, and proves

```lean
∫⁻ u, r7TargetSquareDensity L beta Set.univ t u =
  ENNReal.ofReal ((1 +
    (scalarPolynomialPhaseCoefficientSq beta t / Real.exp (-L)) ^ 2) ^ (-1 / 2))
```

Its proof unfolds the literal raw density, proves integrability of the real
rescaled fibre and its pointwise nonnegativity, applies
`MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, and invokes the prior
real Gaussian rescaling atom.

Scope is confined to this raw fixed fibre. The result contains no outer
square Gaussian integration, `r7PhysicalNormalizerInv`, full posterior `D`
marginal, manuscript `q_L` identification, uniformity, Scheffé, or TV claim.

# R7 target square-fibre `ENNReal` producer — blueprint

**Stage:** 03 analytic producer, fixed square fibre.  
**Status:** passed for raw `r7TargetSquareDensity`; full `D` remains separate.

For a fixed `t` whose literal square coefficient is positive, convert the
rescaled real Gaussian integral into

```lean
∫⁻ u, r7TargetSquareDensity L beta univ t u =
  ENNReal.ofReal (1 + (a / exp (-L))^2)^(-1/2)
```

with `a = scalarPolynomialPhaseCoefficientSq beta t`.

The proof separately establishes integrability, pointwise nonnegativity, and
the `ofReal_integral_eq_lintegral_ofReal` bridge, then invokes the fixed-fibre
real rescaling theorem. It neither includes the outer square Gaussian factor
nor `r7PhysicalNormalizerInv`; those are the next full-
`D` marginal steps.

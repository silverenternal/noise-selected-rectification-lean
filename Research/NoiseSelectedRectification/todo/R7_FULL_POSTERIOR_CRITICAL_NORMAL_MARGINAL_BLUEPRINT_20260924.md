# R7 full critical normal marginal — blueprint

**Stage:** 03 analytic producer, source expansion.  
**Status:** passed only through the literal one-dimensional integral and the critical coefficient match.

For the actual full density `D`, prove

```lean
taggedNormalMarginal (D L beta) (t, s) =
  ∫⁻ u, r7PhysicalNormalizerInv L beta •
    r7TargetJointSquareDensity L beta Set.univ t u
```

and, at `beta = 1/2`, prove

```lean
scalarPolynomialPhaseCoefficientSq (1 / 2) t =
  exp (-t / 2) * sqrt (1 + t).
```

The latter is precisely the square-coordinate version of the manuscript's
critical coefficient. The next producer must evaluate the displayed ENNReal
integral, including the rescaled-normal Jacobian and physical normalizer, in
a form that can be compared with the manuscript soft-cutoff factor. No `Q`
object or candidate limit is admitted in this route.

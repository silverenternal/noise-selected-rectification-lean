# R7 full-posterior escape reference density — blueprint

**Stage:** 02 reference normalization.  
**Status:** passed as an exact full-`D` density flattening; the manuscript (q_L) identity remains open.

## Checked density

For every `A > 0`, define

```lean
fullEscapeReferenceDensity L beta A z =
  escapeSquareLogDensity A z *
    escapeInverseDensity A (taggedNormalMarginal (D L beta)) z
```

The literal physical posterior, after physical-to-tagged and escape maps, is
exactly

```lean
escapePositiveReference.withDensity (fullEscapeReferenceDensity L beta A)
```

The proof composes the already checked full-posterior escape formula with
`MeasureTheory.withDensity_mul` and uses measurability of the actual `D`
normal marginal.  It contains no selected-head candidate and no `Q`.

## Boundary to the manuscript formula

At `beta = 1/2` and `A = log (1 + T_L)`, the manuscript's equation (17) is a
one-dimensional density against counting-sign times ordinary Lebesgue measure
on `r > 0`:

\[
q_L(r)=\frac{A h(Ar)D_{\rm soft}(g(Ar)-g(A))}{K_L}.
\]

The checked density above is relative to
`escapePositiveReference = (count × volume)|_{Bool × (0,∞)}` and is still
defined by the literal normal integral `taggedNormalMarginal (D L beta)`.
To identify it with (q_L), the next theorem must prove the normal integral
in closed form, multiply it with the displayed square/log Jacobian, prove the
normalizer correspondence, and establish the sign factor and support
conventions.  None follows from `D`--`Q` contraction.

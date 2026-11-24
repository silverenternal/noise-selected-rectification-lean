# N1 affine integrable separable envelope blueprint (2026-09-24)

## Algebraic atom

For the literal coupled quadratic,

```text
(a + t)^2 + t^2 >= (1/4) * a^2 + (1/4) * t^2.
```

After multiplication by `12`, the difference is

```text
(3*a + 4*t)^2 + 5*t^2,
```

so the bound has a direct sum-of-squares proof.

## Envelope

Use the same one-dimensional function in both coordinates:

```text
g(x) = ENNReal.ofReal (Real.exp (-(1/4) * x^2)).
```

Then prove

```text
affineCoupledDensity a t <= g(a) * g(t).
```

Unlike the earlier `affineBaseWeight = 1`, both factors are integrable on the
whole real axis.

## Consumer chain

1. Prove measurability of `g`.
2. Convert `integrable_exp_neg_mul_sq` at coefficient `1/4` into
   `lintegral g < infinity` for each coordinate.
3. Apply the existing product-section domination theorem on arbitrary Borel
   `normalWindow × tangentBase`.
4. Bound both restricted envelope integrals by their full-axis integrals,
   proving every such cylinder has finite coupled mass.
5. Specialize to the tangent-base-only disjointified coordinate cells and,
   through the exact COV already proved, to the literal physical cells.
6. Prove the full product plane has finite coupled mass.

No canonical region or charge enters this analytic atom.


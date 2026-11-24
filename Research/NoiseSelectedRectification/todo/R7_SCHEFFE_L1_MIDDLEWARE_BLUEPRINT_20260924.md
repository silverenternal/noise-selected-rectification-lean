# R7 Scheffé `L¹` middleware — 00→01 blueprint

**Stage 00 literal measure interface.**  Fix one measurable space `X`, one
unchanged measure `μ`, nonnegative real densities `p n : X → ℝ`, and target
`q : X → ℝ`.  The desired conclusion is the literal real integral

```text
∫ x, |p n x - q x| ∂μ → 0.
```

No map, pushforward, Radon–Nikodym replacement, half-`L¹` convention, or
moving reference measure is part of this generic middleware.

**Stage 01 proof route.**

1. Define the deficit `(q-p n)⁺`.
2. Dominate it almost everywhere by the integrable target `q`, using
   nonnegativity of both densities.
3. Transfer a.e. pointwise convergence through the continuous positive-part
   map and apply dominated convergence to the deficit.
4. Use equality of the literal integrals of `p n` and `q` to rewrite
   `∫|p n-q|` as twice the deficit integral.

The eventual R7 application must separately instantiate `X`, `μ`, `p`, and
`q` with the already audited escape reference and exact posterior/target
densities.

# R7 physical normalizer / manuscript parameter alignment blueprint (2026-09-24)

## Exact registered identity

In `R7PhysicalNormalizerPhaseBridge20260918.lean`,
`scalarPhysicalIteratedNormalizer_eq_exp_neg_scale_mul_K` proves, for every
real `L, beta`,

```text
scalarPhysicalIteratedNormalizer L beta
 = exp(-L) / sqrt(2*pi) * scalarEquation49K L beta.
```

The left side is the explicit iterated scalar Gaussian integral with fibre
likelihood scale `exp (-L)`.  `r7PhysicalNormalizerInv L beta` is definitionally
`(ofReal (scalarPhysicalIteratedNormalizer L beta))⁻¹`.

## Remaining alignment

A manuscript epsilon statement needs a source-verified equation relating its
`epsilon` to `exp (-L)` (and any cutoff/root convention).  No conversion may
be inferred from notation or from this finite-parameter equality alone.

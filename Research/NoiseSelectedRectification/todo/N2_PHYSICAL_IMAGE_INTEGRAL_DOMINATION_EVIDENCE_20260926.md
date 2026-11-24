# N2 physical image integral domination evidence (2026-09-26)

## Kernel-checked artifact

`N2PhysicalImageIntegralDomination20260926.lean` proves
`VPSP.N2PhysicalImageIntegralDomination20260926.lintegral_image_le_const_mul_pullback`.

For a measurable embedding `f : α → β`, source measure `μ`, target measure `ν`,
constant `C`, and the explicit measure domination

```
ν ≤ C • Measure.map f μ,
```

the restricted target integral on the literal image of every measurable source
cell is bounded by the same constant times the pulled-back source integral:

```
∫⁻ y, g y ∂(ν.restrict (f '' s))
  ≤ C * ∫⁻ x, g (f x) ∂(μ.restrict s).
```

The proof uses `Measure.restrict_map`, injectivity of the measurable embedding,
measure monotonicity for `lintegral`, and `lintegral_map`; focused Lean replay
passes with only the standard trusted axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Boundary

This is a quantitative map-side transport certificate. It does not prove that
the physical Hausdorff/coarea measure is dominated by the chart pushforward,
construct the domination constant for NSR cells, or provide epsilon-dependent
normal transport. Those remain explicit N2 caller obligations.

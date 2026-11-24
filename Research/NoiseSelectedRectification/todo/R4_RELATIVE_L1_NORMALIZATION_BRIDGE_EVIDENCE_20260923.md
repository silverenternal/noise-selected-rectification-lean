# R4 relative `L¹` normalization bridge — evidence (2026-09-23)

## Question

Can the manuscript's relative raw-density error `(Erel)` be converted into a
literal normalized-density/TV estimate without replacing the actual evidence
by the reference evidence?

## Checked Lean artifact

`R4RelativeL1NormalizationBridge20260923.lean` proves, for integrable real
densities on an arbitrary measure space:

1. a raw relative `L¹` error controls the literal normalizer ratio;
2. an exact normalized-density difference decomposition;
3. normalized `L¹` error is at most twice raw error divided by the actual
evidence, under positive actual/reference evidences and reference
nonnegativity;
4. if `D ≤ θ C`, `θ < 1`, and `C > 0`, then
`∫ |f/A - g/C| ≤ 2θ/(1-θ)`.

The final statement uses the separately checked actual-evidence positivity
atom, so no denominator is silently exchanged.

## Validation

- `lake env lean Research/NoiseSelectedRectification/R4RelativeL1NormalizationBridge20260923.lean` passed.
- The module is registered in `lakefile.lean` and trusted-boundary imports.
- Its printed axiom reports contain only standard Lean foundations; there is
no `sorry`, custom axiom, or opaque theorem source.

## Boundary

This is the algebraic `(Erel) → (TVrel)` bridge. It does not prove R4's
kernel/moment estimate supplying `D ≤ θ C`; that remains a distinct analytic
input. The integral bound equals twice total variation under `TV = L¹/2`.

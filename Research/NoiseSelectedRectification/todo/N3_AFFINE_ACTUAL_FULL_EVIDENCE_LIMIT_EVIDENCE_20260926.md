# N3 actual affine full-evidence coefficient (2026-09-26)

## Exact target and predecessor

The target is the **complete ambient** real evidence of the registered
`affineSheetStandardGaussianPrior` and the literal residual likelihood,
divided by the normal noise scale `ε`. No selected-cell sum, alternate
allocation, or cell normalizer enters the statement. The predecessor is the
same global normal×absolute-physical-tangent product density proved in
`N2AffineGlobalPhysicalProductDensity20260926.lean`.

## Checked result

`N3AffineActualFullEvidenceLimit20260926.lean` proves that the full
evidence equals the integral of the shared real product density over the
whole `ℝ×ℝ`. Normal-only affine rescaling gives the exact identity

```text
fullEvidence(ε) / ε
  = ∫(u,t), gaussianPDFReal 0 1 (εu)
      * exp(-u²/2) * gaussianPDFReal 0 1 t.
```

Dominated convergence applies with the integrable, noise-independent
majorant obtained by replacing `gaussianPDFReal 0 1 (εu)` by
`gaussianPDFReal 0 1 0`. The limiting integral is **exactly 1**, proved from
the registered Gaussian PDF normalization. Thus

```text
fullEvidence(ε) / ε → 1  as ε ↓ 0.
```

The coefficient is strictly positive. This is independent of the still
open exchange of a countable selected-cell sum; any such exchange must
reconcile its coefficient series with this value, after controlling the
promoted complement at the same scale.

Focused check from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N3AffineActualFullEvidenceLimit20260926.lean
```

The command exits `0`. All printed theorems use only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` or new axiom is present.

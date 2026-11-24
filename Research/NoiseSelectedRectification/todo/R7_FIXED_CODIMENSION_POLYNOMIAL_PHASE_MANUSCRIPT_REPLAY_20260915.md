# R7 fixed-codimension polynomial-phase manuscript replay

Date: 2026-09-15

Status: **passed source-integration and reproducibility replay.** This record
does not establish priority, firstness, journal quartile, or submission
readiness.

## Integrated scope

`log_tail_main.tex` now inputs
`log_tail_fixed_codimension_polynomial_phase_extension.tex`. The latter gives
the fixed integer `d>=1`, fixed real `beta` Gaussian family

```text
F_(d,beta)(x,y) = exp(-x^2/(2d)) (1+x^2)^beta y
```

under its normalized Gaussian-product tilt. With `q=d beta`, it proves the
three normalizer and joint-TV regimes separated by `q=1/2`, equivalently
`beta=1/(2d)`. The source explicitly defines the normalized law to which all
TV statements refer. It includes the exact Gaussian reduction, root scale,
normalizer estimates, fibre Jacobian, phasewise densities, and Scheffe step.

The independent assembled-source audit is
`R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_POST_INTEGRATION_AUDIT_20260915.md`.
It found no mathematical defect preventing integration. The separate evidence
records remain
`R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_NORMALIZER_EVIDENCE_20260915.md` and
`R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_JOINT_TV_AUDIT_20260915.md`.

## Reproducible build

From `manuscript/r2_beta_phase`, two consecutive commands succeeded:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

The second log has no undefined reference, citation, warning, overfull-box,
underfull-box, or fatal diagnostic. `pdfinfo` reports a 20-page A4,
unencrypted PDF. `pdffonts` reports every listed font embedded. Rendered
pages 15--17, containing the new theorem and proof, were checked for clipping,
overlap, blank output, literal TeX commands, and unreadable formulae.

Final hashes:

```text
fc36071d7065c7f71589e4cd4afce3e0e10dd295fc28d1fb9835a488cb453326  log_tail_main.tex
44c61547d3c8fa1277f532729117d1bcb36b472871531af340c6a1cf6804b251  log_tail_fixed_codimension_polynomial_phase_extension.tex
3266e140827ae2c781b8f533ae2fa59ecc91b7ecc3a4a62d743ae61319192d08  log_tail_main.pdf
```

## Claim boundary

The Lean file `R7FixedCodimensionPolynomialPhaseLeanAtoms.lean` checks only
the phase-threshold algebra. No direct theorem-level source comparison has
been completed for this polynomial fixed-codimension law. Therefore this
integration supplies scoped proof and reproducibility evidence only; R7
remains `priority_unverified`.

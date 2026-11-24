# R7 log-power asymmetric-coefficient manuscript replay (2026-09-14)

Status: **passed current-source integration and visual replay; priority
unverified.** This records the active-manuscript integration of a scoped
exact-family theorem. It does not establish literature priority or submission
readiness.

## Integrated theorem and audit boundary

`log_tail_main.tex` now includes
`log_tail_logpower_asymmetric_coefficient_extension.tex`. For a fixed real
`eta` and a fixed Borel coefficient bounded above and away from zero with
positive one-sided limits, it proves reciprocal-tail sign weights in the
escape phases `eta <= 1` and the reciprocal-coefficient tight law for
`eta > 1`. The theorem, tail-asymmetry counterexample, and lower-bound
necessity boundary are independently documented in
`R7_LOGPOWER_ASYMMETRIC_COEFFICIENT_{BLUEPRINT,EVIDENCE,AUDIT}_20260914.md`.
It is not a theorem for arbitrary slowly varying coefficients, unbounded or
vanishing coefficients, general noncompact fibres, or NSR-S posteriors.

## Reproducibility

The active source SHA-256 is
`a134e6de985d6e05af254b528311b24dfce535d536b83df864c4e5c4894018fd`; the
integrated extension SHA-256 is
`43a86644787b7fe68eda7547debd743bf3a8c6851d878f8c95ff29eee6283132`.
The corrected standalone proof source SHA-256 is
`c7c3c7bbbe369a83c132056f43db25eb7f535a50f86efb134898556f346f4aa0`.

From `manuscript/r2_beta_phase`, each command completed twice with exit zero:

```text
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_r7_logpower_integrated_replay_20260914 \
  log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_r7_logpower_integrated_replay_20260914 \
  log_tail_logpower_asymmetric_coefficient_standalone.tex
```

The current main PDF has SHA-256
`9cb4a8eb499a4a3bf9a2e3d93205854b05db072a7249f0dbd4d6c0052e03013d`, nine
A4 pages, and no final `Warning`, `Undefined`, `Overfull`, `Underfull`,
`LaTeX Error`, or TeX error marker. The standalone two-page PDF has SHA-256
`c42a5203e52ce54b6e01365b42c3e5cf9dd6de60a3d55c899aae4e3b9ec1667f`.

The newly integrated theorem/proof pages and their continuation were rendered
at 150 dpi and inspected. Displayed formulae, total-variation notation,
paragraph transitions, and the following source-comparison section are
legible, with no clipping, overlap, missing glyph, or black-square defect.

## Disposition

This passes an analytic and manuscript-integration atom for the displayed
exact family. It does not close the direct primary-source comparison, current
Q2 ranking/fit, independent full-release audit, or publication gate. R7
remains `priority_unverified`.

# R7 affine branch-matrix Lean/manuscript bridge audit

Date: 2026-09-15

Status: **scoped bridge integrated and replayed; R7 remains
`priority_unverified`.**

`R7AffineBranchFixedMatrixPhaseBridge.lean` applies to the same fixed
finite-dimensional two-branch, invertible-matrix setting stated in
`manuscript/r2_beta_phase/log_tail_branch_fixed_matrix_polynomial_phase_extension.tex`.
It checks the exact affine unnormalised normal-fibre mass

```text
commonPrecisionNormalizer(q, s) * |det A|^(-1),
```

and identifies the resulting two-branch positive mass ratio with the
manuscript's inverse-determinant sign weight.  Its sharp finite-dimensional
boundary is that the ratio is one half exactly when the two absolute
determinants agree.

The proof-boundary paragraph of `manuscript/r2_beta_phase/log_tail_main.tex`
now states precisely this coverage.  It expressly excludes the manuscript's
Gaussian-product prior tilt, determinant factoring in equation (55),
branchwise coordinate change in equation (58), cutoff asymptotics, and total
variation argument.  Thus this Lean result calibrates one determinant/sign
factor; it does not certify the full manuscript theorem, novelty, journal
fit, or submission readiness.

## Reproduction

```sh
lake build Research.NoiseSelectedRectification.R7AffineBranchFixedMatrixPhaseBridge
cd Research/NoiseSelectedRectification/manuscript/r2_beta_phase
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
! rg -n 'Undefined|LaTeX Warning|Overfull' /tmp/nsr_r7_pdflatex1.log /tmp/nsr_r7_pdflatex2.log
pdfinfo log_tail_main.pdf | rg 'Pages|Page size'
git diff --check
```

The replay produced a 22-page A4 PDF with no matching diagnostics in either
log.  The Lean target and `git diff --check` passed.

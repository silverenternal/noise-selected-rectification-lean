# R7 two-sided sign-ratio manuscript replay (2026-09-15)

Status: **passed for scoped manuscript integration and reproducibility.**
This is neither a priority nor a submission-readiness record.

## Integrated claim and evidence chain

`manuscript/r2_beta_phase/log_tail_main.tex` now takes
`log_tail_two_sided_sign_ratio_criterion_extension.tex` as its eighth direct
input. It replaces the former one-sided Cesaro component with its strict
two-sided specialization: independently bounded Borel `a_+` and `a_-` in the
exact `H_eta(x^2)` family, fixed `eta<=1`, and a sign-marginal iff in terms
of `A_+/(A_++A_-)`.

The conventional proof and independent mathematical audit are
`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_EVIDENCE_20260914.md` and
`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_INDEPENDENT_AUDIT_20260914.md`.
The closest recovered readable source comparison is
`R7_TWO_SIDED_SIGN_RATIO_PRIMARY_COMPARISON_20260915.md`. It identifies
Drasin (1968) only as scalar context and expressly leaves priority
unverified.

The integrated text retains all material boundaries: no joint-TV criterion,
no `eta>1` claim, no arbitrary-coefficient or general noncompact-fibre
claim. Its `a_+=b`, `a_-=2b` construction has constant ratio `2/3` despite
oscillation of both individual reciprocal-Cesaro means, so the conclusion
does not silently impose convergence of either individual mean.

## Reproduction

From `manuscript/r2_beta_phase`, the following commands completed twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n 'undefined|LaTeX Warning|Citation|Reference|Error|Overfull|Underfull|^!' log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
sha256sum log_tail_main.tex log_tail_two_sided_sign_ratio_criterion_extension.tex log_tail_main.pdf
```

The diagnostic scan had no matches. `pdfinfo` reports a 12-page A4 PDF, and
every `pdffonts` row is embedded and subsetted. The replay hashes were:

```text
log_tail_main.tex  ad80701e2ef4a0de0f5f6cb8fa2fee6a295d400ac326e0af00f97b0148b64974
log_tail_two_sided_sign_ratio_criterion_extension.tex  ed3cefa544cdd737ebb77c524b7a4e0ffc129a5edbf13bd973023b07f13bd436
log_tail_main.pdf  e7c27851695c7c7df6b03f3503e00b9561c86bd5ba58f4df3f7dec4f9e65a72a
```

PDF hashes can vary with generated metadata. The proposition and its proof
were also extracted from pages 8--9 to confirm that the displayed ratio,
the iff, and the separating example occur in the compiled artifact.

## Decision

This closes the scoped proof/source-comparison/manuscript/reproducibility
item. The historical eleven-page replay remains a replay of its earlier
source and is not evidence for this revision. R7 remains
`priority_unverified`; the finite comparator screen does not establish
originality, firstness, Q2 fit, or submission readiness.

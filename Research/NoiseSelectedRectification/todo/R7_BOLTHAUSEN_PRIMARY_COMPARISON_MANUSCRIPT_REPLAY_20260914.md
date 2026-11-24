# R7 Bolthausen primary-comparison manuscript replay (2026-09-14)

Status: **passed as a bounded comparison integration/reproducibility record.**
The current R7 manuscript cites the direct primary text in
`R7_BOLTHAUSEN_1987_COMPACT_MANIFOLD_NORMALIZED_COMPARATOR_20260914.md`.
Its prose states only that the checked compact-manifold tilted-law theorem
does not directly instantiate the R7 noncompact escape family. It records
Bolthausen as relevant normalized-law methodology and explicitly retains the
no-priority boundary.

## Reproduction

From `manuscript/r2_beta_phase`, run twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdfinfo log_tail_main.pdf
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|! )' log_tail_main.log
```

Both 2026-09-14 invocations exited zero. The current source SHA-256 is

```text
08ecd6087d23db75b42a04f2e28d4a087d3b164552caeed32d56a19e9f2a7d79
```

and the eleven-page A4 PDF SHA-256 is

```text
e69d9fbef235e88b14634de2ece00c838f784e616c3010e6c6e8c9fd29cedef9.
```

The second-pass diagnostic scan had no warning, undefined reference,
overfull/underfull box, or TeX error marker. `git diff --check` and the
11172-declaration trusted-boundary replay pass. The Lean replay does not
formalize any integral asymptotic or the source comparison.

## Decision

This adds one readable, page-level primary comparison to the current
manuscript. It does not make the source screen exhaustive, verify Q2 fit, or
permit a priority or submission-ready claim. R7 remains
`priority_unverified`.

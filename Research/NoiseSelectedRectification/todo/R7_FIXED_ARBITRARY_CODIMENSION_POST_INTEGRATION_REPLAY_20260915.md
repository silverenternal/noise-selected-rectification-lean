# R7 fixed arbitrary-codimension post-integration replay (2026-09-15)

Status: **source integration and reproducibility passed for the stated
fixed-finite-dimensional Gaussian family.** This replay does not supply an
additional independent mathematical audit, a general noncompact-fibre theorem,
source priority, originality, Q2 classification, or submission readiness.

## Integrated scope

`manuscript/r2_beta_phase/log_tail_codimension_two_escape_extension.tex` is
now the ninth input of `log_tail_main.tex` under the heading ``A
fixed-codimension Gaussian escape family.'' It states the exact result for
every fixed integer `d >= 1`, bounded positive Borel branches, and coefficient
`exp(-x^2/(2d))`. It includes the exact normalizer, sign-ratio iff,
cumulative-coordinate/residual joint-TV bound, and the subcritical and
supercritical wrong-exponent boundary. The former three-dimensional family is
identified explicitly as the `d=2` specialization.

The independently audited conventional derivation is
`R7_FIXED_ARBITRARY_CODIMENSION_CRITICAL_GAUSSIAN_ESCAPE_EVIDENCE_20260915.md`,
with audit
`R7_FIXED_ARBITRARY_CODIMENSION_CRITICAL_GAUSSIAN_ESCAPE_INDEPENDENT_AUDIT_20260915.md`.
The manuscript retains its exact-family, fixed-dimension, and bounded-source
comparison limitations.

## Standard-directory replay

From `manuscript/r2_beta_phase`, the following commands completed on
2026-09-15:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n -i 'undefined|LaTeX Warning|Citation.*undefined|Reference.*undefined|Overfull|Underfull|^!|Error' log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
sha256sum log_tail_main.tex log_tail_codimension_two_escape_extension.tex \
  log_tail_main.pdf
```

Both `pdflatex` passes exited successfully. The diagnostic scan had no selected
mathematical, reference, warning, or layout match; its sole `Error` substring
was the package name `infwarerr`. `pdfinfo` reports 16 A4 pages, PDF 1.7, and
no encryption. `pdffonts` reports every listed font embedded.

The resulting hashes are:

```text
c2af8e22e832f74d5c17a86567a4ae7caddf6bd31f273194e28c9dca99c7431f  log_tail_main.tex
89f049c204b47ac9aafe0e1c83549d562fd4d89a0ec535b237e3e30d60a58aa9  log_tail_codimension_two_escape_extension.tex
7e5f1d66eee63e4dd8bc53d6707f99966aebaa95d25e892811bf36936f1856f6  log_tail_main.pdf
```

This demonstrates that the standard manuscript source graph compiles and
renders at the stated scope. R7 remains `priority_unverified` pending its
separate direct-comparator, priority, and journal-fit gates.

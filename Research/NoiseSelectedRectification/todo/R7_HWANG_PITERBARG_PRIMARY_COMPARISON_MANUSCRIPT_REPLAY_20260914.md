# R7 Hwang/Piterbarg primary-comparison manuscript replay (2026-09-14)

Status: **passed as a bounded source-comparison integration and reproducible
manuscript revision.** This record does not establish priority, originality,
Q2 fit, acceptance, or submission readiness.

## Integrated source scope

The canonical `manuscript/r2_beta_phase/log_tail_main.tex` now cites and
describes the theorem-page comparisons in:

1. `R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260914.md`; and
2. `R7_PITERBARG_FATALOV_MATHNET_PRIMARY_THEOREM_COMPARISON_20260914.md`.

The manuscript says only that Hwang's finite-minimum/compact-manifold weak
limits and Piterbarg--Fatalov's compact-manifold/finitely-many-boundary-minima
scalar asymptotics do not instantiate the displayed R7 noncompact,
coercivity-decaying escape family. It expressly calls each comparison bounded
and non-exhaustive. It makes no firstness claim.

## Reproduction

From `manuscript/r2_beta_phase`, the following completed twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n 'undefined|LaTeX Warning|Citation|Reference|Error|Overfull|Underfull' \
  log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
sha256sum log_tail_main.tex log_tail_main.pdf
```

The diagnostic scan has no matches. `pdfinfo` reports an eleven-page PDF, and
every `pdffonts` row reports embedded and subsetted fonts. The frozen hashes
are:

```text
log_tail_main.tex  3cf027be77a9519c1c2e52df22a8781442208ff5bbc56c3bfcd329e8b6aa9d40
log_tail_main.pdf  f682496c3fac3e14068a6f893cc2e6fd2e7ec261e4598d74610052fc2d71a382
```

Rendered page 10 was inspected at 150 dpi: both added comparison paragraphs
fit inside the text block and the following reproducibility section starts
cleanly. `git diff --check` passed after the replay.

## Decision

The readable-comparator screen has advanced: both previously inaccessible
Hwang and Piterbarg--Fatalov texts now have source hashes and theorem-page
scope comparisons. The screen remains finite rather than exhaustive, the
two-sided sign-ratio atom remains outside the manuscript pending its own
source comparison, and the verified-Q2 and publisher-package gates remain
open. R7 therefore remains `priority_unverified`.

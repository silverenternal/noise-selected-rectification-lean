# R7 Bilodeau primary-comparison manuscript replay (2026-09-14)

Status: **passed as bounded comparison integration and reproducibility.**
The current R7 source cites the readable Bilodeau--Tang--Stringer (2023)
unbounded-latent comparison. It accurately restricts the source to its
displayed single finite nondegenerate mode and global separation setting, and
does not represent unbounded integration alone as covering R7's noncompact
escape family. No priority or submission claim is made.

The page-level source comparison is
`R7_BILODEAU_TANG_STRINGER_2023_UNBOUNDED_LATENT_COMPARATOR_20260914.md`.

## Reproduction

From `manuscript/r2_beta_phase`, execute twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdfinfo log_tail_main.pdf
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|! )' log_tail_main.log
```

Both 2026-09-14 passes exited zero. Current source SHA-256:

```text
3175cbb8bbf9032f3d57e281864e1fdd021e9bc55cedd8ce487e01fb7468788a
```

Current eleven-page A4 PDF SHA-256:

```text
0e821abb8dd5edd865d91432ccd3a41a57f3c5277fd6dca33d046389ad444f3a.
```

The final log scan has no warning, undefined reference, overfull/underfull
box, or TeX error marker. `git diff --check` and the 11172-declaration
trusted-boundary replay pass; the Lean audit does not formalize the analytic
or literature result.

## Decision

The R7 comparison screen has one more readable theorem-text row, but it is
not exhaustive. The current route remains `priority_unverified`; Q2 provider
evidence and final publisher-format work remain open.

# R7 Drasin primary-comparison manuscript replay (2026-09-14)

Status: **passed as a manuscript-integration and reproducibility record.**
This records the source revision that adds the already-read Drasin (1968)
comparison to the active R7 draft.  It does not make a priority, novelty,
Q2-fit, or submission-ready claim.

## Integrated scope

`manuscript/r2_beta_phase/log_tail_main.tex` now cites Drasin's scalar
Tauberian/slow-variation work in the primary-comparison section and states
only the checked boundary: its displayed scalar convolution theorems do not
instantiate the noncompact minimum set, Gaussian normal fibre, asymmetric
normal coefficient, normalized escape law, or joint total-variation
conclusion of the R7 exact family.  The source explicitly says that Drasin
is classical context, not evidence that R7 originated a slow-variation
mechanism.  The page-level source record remains
`R7_LOGPOWER_ASYMMETRIC_PRIMARY_COMPARATOR_20260914.md`.

## Reproduction

From `manuscript/r2_beta_phase`, run twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdfinfo log_tail_main.pdf
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|! )' log_tail_main.log
```

Both 2026-09-14 invocations exited zero.  The source SHA-256 was

```text
4952ea8b7d4577e52d94b2733acf73d437a590d19d6475cb3be6f0a6846c28b9
```

and the resulting nine-page A4 PDF SHA-256 was

```text
4620facb47d5cdcd423df9f8c9f5b0981adb845461fe2aea29b7d0e1e033d34f.
```

The second-pass log had no LaTeX warning, undefined reference, overfull or
underfull box, or TeX error marker.  `git diff --check` also passed.

## Decision

This closes the narrow manuscript-integration item only.  It does not turn
the finite comparison into an exhaustive literature screen.  R7 remains
`priority_unverified`; readable direct-comparator recovery, verified Q2
provider evidence, and final release audit remain open.

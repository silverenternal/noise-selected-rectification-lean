# R7 primary-comparison manuscript integration replay (2026-09-14)

Status: **passed current-source integration and build replay; priority remains
unverified.** This records the release-relevant manuscript revision that adds
the two already-read direct comparisons. It does not convert those bounded
non-inclusion results into a sufficient priority screen.

Supersession note (2026-09-14): this seven-page comparison-integration replay
is retained for its hashed source revision. The active source subsequently
gained the log-power asymmetric-coefficient extension; its current nine-page
replay is `R7_LOGPOWER_ASYMMETRIC_COEFFICIENT_MANUSCRIPT_REPLAY_20260914.md`.

## Integrated comparison

`manuscript/r2_beta_phase/log_tail_main.tex` now cites and scope-compares:

1. Ievlev, arXiv:2608.02626v1, whose checked compact-minimum and finite
   supplied-atlas hypotheses exclude direct instantiation of R7;
2. Schillings--Sprungk--Wacker (2020), whose checked unique-minimizer and
   positive-definite-Hessian hypotheses exclude direct instantiation of R7.

The new prose explicitly calls these hypothesis/conclusion comparisons
non-exhaustive. It neither mentions Hwang as a non-inclusion result nor makes
any originality, firstness, Q2, or submission-ready claim. The underlying
source evidence is
`R7_DIRECT_NONCOMPACT_LOGTAIL_COMPARATOR_20260914.md` and
`R7_NONCOMPACT_NORMALIZED_LAPLACE_COMPARATOR_20260914.md`.

## Reproducibility

The current source SHA-256 is
`a84a60a327c068cbb9777ec85c66825f1e38bdcbade14dd0a5e17ff244d28303`.
From `manuscript/r2_beta_phase`, the following completed twice with exit zero:

```text
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_r7_comparison_replay_20260914 log_tail_main.tex
```

The second-pass PDF has SHA-256
`00de15f29c158d269651e7bc0a2ffa2a31609963eb5b932bf942e6a6b6ceb4a2`.
`pdfinfo` reports seven A4 pages. Its final log contains no `Warning`,
`Undefined`, `Overfull`, `Underfull`, `LaTeX Error`, or TeX error marker.
Text extraction contains the Ievlev and Schillings--Sprungk--Wacker
comparison paragraph and the explicit “not an exhaustive literature result”
boundary.

## Disposition

This completes an active-manuscript bibliography/comparison integration item.
The direct-comparator screen remains incomplete because Hwang's primary text
and potentially other directly relevant sources remain unread. The correct
R7 status remains `priority_unverified`, not `submission_ready`.

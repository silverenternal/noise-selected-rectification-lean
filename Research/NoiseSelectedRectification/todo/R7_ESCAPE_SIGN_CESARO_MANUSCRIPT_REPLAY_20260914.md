# R7 escape-sign Cesaro manuscript replay (2026-09-14)

Status: **passed as a scoped manuscript integration/reproducibility record.**
The active R7 source now inputs eight components, including
`log_tail_sign_cesaro_criterion_extension.tex`.  The added proposition gives
an if-and-only-if criterion only for the sign marginal of the displayed
one-sided bounded-coefficient `eta <= 1` family.  Its conventional proof and
independent audit are
`R7_ESCAPE_SIGN_CESARO_CRITERION_EVIDENCE_20260914.md` and
`R7_ESCAPE_SIGN_CESARO_CRITERION_INDEPENDENT_AUDIT_20260914.md`.

The source explicitly excludes joint-TV, two-varying-side, `eta>1`, general
noncompact-fibre, priority, and submission claims.  The earlier
`R7_TEN_PAGE_RELEASE_LEVEL_INDEPENDENT_AUDIT_20260914.md` applies to the
preceding frozen seven-component revision; its positive scope/claim findings
remain relevant, but this new component is supported separately by its own
independent audit.

## Reproduction

From `manuscript/r2_beta_phase`, run twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdfinfo log_tail_main.pdf
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|! )' log_tail_main.log
```

Both 2026-09-14 invocations exited zero.  The current source SHA-256 is

```text
f73320946de4b6e13658de646e7655e3f92b456167341dda63ea2c61854aec84
```

and the ten-page A4 PDF SHA-256 is

```text
0412d54c32215a096937990afcb6362ff4cf99e73bc7ac90adc4bcd2c7e0b3b5.
```

The second-pass log had no LaTeX warning, undefined reference, overfull or
underfull box, or TeX error marker. Pages 8--9 were rendered at 150 dpi and
visually checked: both scoped coefficient-boundary proofs are present,
readable, and free of clipping or overlap. `git diff --check` and the
11172-declaration trusted-boundary replay pass; Lean does not formalize these
integral arguments.

## Decision

This closes the scoped proof/audit/manuscript item. R7 remains
`priority_unverified`: its direct primary comparison screen, provider-returned
Q2 category/quartile, and final publisher-format release audit remain open.

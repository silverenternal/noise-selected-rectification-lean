# R7 escape-coefficient oscillation manuscript replay (2026-09-14)

Status: **passed as a scoped manuscript integration/reproducibility record.**
The active R7 draft now inputs
`log_tail_coefficient_oscillation_boundary_extension.tex`.  Its complete
conventional proof shows that, for every fixed `eta <= 1`, one explicit fixed
Borel coefficient in `[1,2]` without a positive-side tail limit
has positive-sign subsequential limits `1/2` and `1/3`.

The mathematical proof and independent adversarial check are respectively
`R7_ESCAPE_COEFFICIENT_OSCILLATION_EVIDENCE_20260914.md` and
`R7_ESCAPE_COEFFICIENT_OSCILLATION_INDEPENDENT_AUDIT_20260914.md`.  The
integration states the exact boundary: it refutes a universal escape theorem
with the tail-limit condition deleted, but does not prove tail limits
necessary, address `eta > 1`, or make novelty/priority/submission claims.

## Reproduction

From `manuscript/r2_beta_phase`, run twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdfinfo log_tail_main.pdf
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|! )' log_tail_main.log
```

Both 2026-09-14 runs exited zero.  The current source SHA-256 is

```text
47c0cd2b79f0c6255389e04bad046fef1b7c336fe6025a61bc6bd429766e602e
```

and the resulting ten-page A4 PDF SHA-256 is

```text
847927d57ade0b1237428aac72f5c447b5251f9ac4bd2648a1d09a2190010a52.
```

The second-pass log had no LaTeX warning, undefined reference, overfull or
underfull box, or TeX error marker.  `git diff --check` and
`lake env lean scripts/NSRTrustedBoundary.lean` also passed; the latter
checked 11172 VPSP declarations.  The Lean replay does not formalize this
integral counterexample.

The final replay also corrects the release-boundary sentence in the source:
completion of the primary theorem table is the gate; that table is not
represented as already complete.

## Decision

This closes a proof/audit/manuscript sharp-boundary item for the exact R7
family.  The primary-source priority screen, provider-returned Q2 record,
and final release audit remain open, so R7 stays `priority_unverified`.

# R7 manuscript convergence build (2026-09-23)

## Scope

This artifact checks the active exact-family draft
`manuscript/r2_beta_phase/log_tail_main.tex`.  It records typesetting and
traceability cleanup only.  It neither proves priority nor closes the physical
R7 coordinate-transport theorem identified in
`R7_CONVERGENCE_SUBMISSION_GATE_AUDIT_20260923.md`.

## Source changes checked

The evidence appendix no longer contains `[TODO: cite ...]` placeholders.  Its
index now points readers to the repository R7 manuscript claim ledger, which
is the authoritative item-by-item record of proof source, independent audit,
scope boundary, and any Lean module.  The label was changed from `Lean
evidence` to `verification trace` so conventional-proof records are not
misrepresented as formalization.

The reproducibility commands in the appendix were shortened and corrected to
match the current directory layout.  The historical expected page count was
updated to the observed 24-page current manuscript.

## Reproduction

From `Research/NoiseSelectedRectification/manuscript/r2_beta_phase`:

```sh
pdflatex -interaction=nonstopmode -halt-on-error   -output-directory /tmp/nsr_r7_convergence_v5 log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error   -output-directory /tmp/nsr_r7_convergence_v5 log_tail_main.tex
rg -n '\[TODO: cite|Overfull \hbox|Undefined|LaTeX Warning|Citation .+ undefined'   /tmp/nsr_r7_convergence_v5/log_tail_main.log
pdfinfo /tmp/nsr_r7_convergence_v5/log_tail_main.pdf
```

Both TeX passes exited `0`.  The diagnostic search returned no matches.
`pdfinfo` reports 24 A4 pages and no encryption.  The generated PDF hash is:

```text
40d279f40836f5f7459fb4ce1b9faccde6198de3eb996f524b2b2fcb991efdb2
```

`git diff --check` also passed.

## Boundary

This is a clean review-draft build.  It does not turn the R7 claim ledger's
finite comparison screen into a novelty result, provide a dated journal-Q2
record, or replace independent analysis of the physical posterior-to-
coordinate pushforward and raw-discrepancy identities.

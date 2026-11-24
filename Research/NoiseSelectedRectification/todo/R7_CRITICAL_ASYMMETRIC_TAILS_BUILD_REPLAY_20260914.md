# R7 critical asymmetric tails build replay

Status: **passed.**  This is a typesetting replay for the standalone
conventional proof.  It does not certify novelty, priority, or a broader
mathematical claim.

## Source

```text
manuscript/r2_beta_phase/log_tail_critical_asymmetric_tails_standalone.tex
```

The source states the fixed Borel-coefficient proposition with distinct
positive limits `c_+` and `c_-`, reciprocal limiting sign weights, the
evidence constant, and the joint total-variation conclusion.

## Commands and result

On 2026-09-14, from `manuscript/r2_beta_phase`, the following command was run
twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error \
  log_tail_critical_asymmetric_tails_standalone.tex
```

Both runs exited successfully.  The resulting PDF reports:

```text
Pages:       2
Page size:   A4 (595.276 x 841.89 points)
PDF version: 1.7
```

The final log was scanned for `LaTeX Warning`, `Undefined`, fatal TeX errors,
`Overfull`, and `Underfull`; none were present.

## Scope

Compilation checks the standalone artifact and its internal mathematical
notation only.  The conventional proof remains limited to the stated exact
family, and this record makes no claim concerning source priority or
submission readiness.

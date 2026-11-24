# R7 log-tail manuscript integration replay

Status: **the self-contained exact-family integration draft compiles and is
proof-review eligible; R7 remains `priority_unverified` and is not
submission-ready.**

This replay implements the validation portion of
`R7_LOG_TAIL_MANUSCRIPT_INTEGRATION_PLAN_20260914.md`.  It does not alter the
shared execution ledger and does not make a priority, novelty, firstness, or
journal-fit conclusion.

## Integrated manuscript structure

The active R7 manuscript is
`manuscript/r2_beta_phase/log_tail_main.tex`.  It has a visible problem and
scope section, inputs `log_tail_section.tex`, gives a scoped primary-source
comparison, and contains a conventional bibliography.  The included section
contains the exact reduction and all three fixed-family regimes in one visible
theorem, rather than referring a reader to a TODO proof record.

The retained `main.tex` has a different role: it is the literal quadratic-tail
calibration draft.  It explicitly directs the exact logarithmic-tail result to
the separately compiled R7 draft.  This separation avoids silently combining
the respective scopes into a purported general phase theorem.

## Proof-scope read

The included theorem defines only

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
```

under a fixed independent standard Gaussian pair.  Its proof visibly gives:

* the exact normalizer reduction and fair sign after the square map;
* dominated convergence and Scheffe for `alpha > 1/2`;
* a unique cutoff, relative-transition bound, outer-tail estimate, and
  normalized-density Scheffe argument for `alpha < 1/2`; and
* the `u = log(1+t)` reduction, `K_L = A + O(1)`, exact transformed density,
  and sign--log-coordinate total-variation limit for `alpha = 1/2`.

This matches the independently recorded proof audit in
`R7_LOG_TAIL_MANUSCRIPT_PROOF_AUDIT_20260914.md` at that exact scope.  The
Lean file mentioned by the manuscript remains explicitly limited to algebraic
calibration; it is not presented as a formal proof of integrals, asymptotics,
or total variation.

## Build replay

Run from `manuscript/r2_beta_phase` on 2026-09-14:

```bash
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

Both passes exited successfully.  The resulting
`log_tail_main.pdf` is a four-page A4 PDF (208116 bytes).  The following
post-build checks found no matches:

```bash
rg -n 'Overfull|Undefined|Warning:' log_tail_main.log
rg -n 'Closest primary source|Mandatory source-comparison insertion|equations \(A\)--\(Q\).*TODO' \
  log_tail_main.tex log_tail_section.tex
```

The scope-language scan found only the intended statements that the priority
comparison is incomplete, that no firstness or submission claim is made, and
that the theorem excludes the broader claimed settings.

`git diff --check` also passed for the manuscript files and this replay
record.

## Remaining release blockers

The primary-source comparison remains incomplete.  The May 2000 Watanabe
author manuscript and the recovered published 2001 Theorems 1--2 have bounded
non-inclusion findings at their displayed scopes; see
`R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md` for the latter. Further
direct noncompact comparators remain unresolved. The compact-support
comparisons in the current bibliography likewise do not determine priority.
Consequently this replay supports only the self-contained-proof and build
properties of the exact family; it does not support a claim that the result
is novel, first, or ready for submission.

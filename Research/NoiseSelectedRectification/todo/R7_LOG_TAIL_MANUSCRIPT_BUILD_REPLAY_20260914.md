# R7 logarithmic-tail manuscript build replay

Status: **passed source-build replay; not a publication gate.** This checks
the current TeX sources for the exact-family R7 draft. It does not establish
the analytic theorem, theorem-level priority, originality, journal fit, or
submission readiness.

## Current-use note (2026-09-14)

The final "Author-manuscript scope correction replay" records the then-current
version boundary.  Its assertion that equivalence to the 2001 journal version
remained unresolved is superseded for published Theorems 1--2 by the direct
PDF comparison in `R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`.  The
build result itself is unchanged, and R7 remains `priority_unverified` while
the broader comparator screen is incomplete.

## Reproducible command

From `manuscript/r2_beta_phase`, run twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/r7_log_tail_compile_20260914_b \
  log_tail_main.tex
```

Both passes completed successfully on 2026-09-14. The output PDF is four A4
pages with title *Escape Classifications for a Noncompact Gaussian Small-Noise
Family*. The second-pass log contains no `Warning`, `Undefined`, `Overfull`,
`Underfull`, or `LaTeX Error` diagnostic.

## Scope-text check

`pdftotext` of the generated PDF contains both of the release boundaries:

```text
The theorem-level priority comparison is still incomplete, so this draft
makes no firstness or submission claim.

It does not state a theorem for general noncompact fibres, general
logarithmic tails, or NSR-S posteriors.
```

The source therefore compiles and retains its intended scope restrictions.
The separate primary-source gate in
`R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md` remains open.

## Current-draft and calibration-draft replay

After the source-status reconciliation on 2026-09-14, the following commands
were each run twice from `manuscript/r2_beta_phase`:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

`log_tail_main.tex`, the active R7 exact-family draft, produced its four-page
PDF. `main.tex`, explicitly marked as the literal-beta calibration draft,
produced its two-page PDF. The final logs contain no `Warning`, `Undefined`,
`Overfull`, `Underfull`, or `LaTeX Error` diagnostics. Extracted text from the
active draft retains the no-firstness/no-submission and exact-family-only
boundaries; extracted text from the calibration draft correctly says that the
independently audited extensions are outside that draft. This is a source
build and scope replay only. It does not pass the R7 primary-source,
originality, journal-fit, or submission gate.

## Author-manuscript scope correction replay

After the recovery of the May 2000 Watanabe author manuscript,
`log_tail_main.tex` was revised so that its comparison says only what has
been checked: the displayed author-manuscript theorems do not state the R7
deterministic Gaussian evidence or escaping total-variation law. It also
states that equivalence to the 2001 journal version and further direct
noncompact comparisons remain unresolved.

Two fresh local passes on 2026-09-14 used:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

Both completed successfully. `pdfinfo log_tail_main.pdf` reports the same
four-page A4 PDF, and the final log has no undefined-reference or LaTeX-error
diagnostic. This corrects manuscript traceability only; R7 remains
`priority_unverified`.

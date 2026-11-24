# R7 current eleven-page release replay audit (2026-09-14)

Status: **passed for the current canonical source's bounded claims,
traceability, and article-class build.**  This record independently replays
the current `manuscript/r2_beta_phase/log_tail_main.tex`.  It does not decide
priority, novelty, a journal quartile, format compliance, or submission
readiness.

## Frozen source and input closure

The audited source has SHA-256

```text
3175cbb8bbf9032f3d57e281864e1fdd021e9bc55cedd8ce487e01fb7468788a
```

It has exactly these eight direct `\input` components, in this order:

1. `log_tail_section.tex`;
2. `log_tail_supercritical_microscopic_extension.tex`;
3. `log_tail_bounded_coefficient_stability_extension.tex`;
4. `log_tail_critical_asymmetric_tails_extension.tex`;
5. `log_tail_logpower_critical_phase_extension.tex`;
6. `log_tail_logpower_asymmetric_coefficient_extension.tex`;
7. `log_tail_coefficient_oscillation_boundary_extension.tex`; and
8. `log_tail_sign_cesaro_criterion_extension.tex`.

This agrees with the eight-input inventory in
`R7_MANUSCRIPT_CLAIM_LEDGER_20260914.md`.  The source contains one base
theorem and seven extension propositions.  The ledger intentionally groups
the two log-power propositions into one claim row, so it inventories seven
current claims: the three-regime classification, supercritical microscopic
law, bounded coefficient stability, critical asymmetric tails,
log-power/asymmetric coefficient classification, oscillation boundary, and
one-sided reciprocal Cesaro sign criterion.

## Abstract and release-language check

The active abstract says "the corresponding evidence constant."  It does
not contain the previously discouraged phrase "new evidence constant".  The
source uses scope-qualified wording: it identifies the explicit Gaussian
family, says that theorem-level priority comparison is incomplete, and makes
no firstness or submission claim.  A source scan found no active claim using
`novel`, `new theorem`, `submission-ready`, or `Q2-ready`.

The critical variable-coefficient input is the asymmetric-tail proposition,
whose conclusion uses the displayed `pi` sign weights; it does not revive
the retired fair-sign conclusion for unequal tail coefficients.

## Reproduction

From `manuscript/r2_beta_phase`, this audit ran:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|Citation|Reference|^!|Error)' \
  log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
sha256sum log_tail_main.tex log_tail_main.pdf
```

Both TeX passes exited zero.  The diagnostic scan had no matches.  `pdfinfo`
reports an eleven-page A4 PDF of 255483 bytes.  `pdffonts` reports every
listed font as embedded and subsetted.  The replay PDF SHA-256 was

```text
daf942fe8f093178cbbbbe336385da57bb7b8c3ad081618f1d5b5db43eac80f5
```

PDF hashes can vary with generated metadata; the source hash above is the
stable object identity.  `git diff --check` also exited zero after the
replay.

## Non-integrated two-sided atom

`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_INDEPENDENT_AUDIT_20260914.md`
does independently pass its exact two-sided sign-marginal calculation.  The
claim ledger correctly excludes it from the eight inputs and seven current
claims.  It has no dedicated readable theorem-level primary-source comparison
and remains `priority_unverified`; it must not be integrated into this source
on the strength of the mathematical audit alone.

## Decision

No manuscript wording repair was required in this replay.  The current source
is reproducible for its stated exact-family claims and remains a bounded
eleven-page article-class object.  The primary-source screen, verified Q2
provider evidence, author-supplied metadata/declarations, and completed
publisher-format package remain open release gates.

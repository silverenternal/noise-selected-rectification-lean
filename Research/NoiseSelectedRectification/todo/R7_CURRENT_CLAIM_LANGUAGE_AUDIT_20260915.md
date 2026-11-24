# R7 current claim-language audit

Date: 2026-09-15

Status: **passed as current-source language control only.** This audit does
not establish priority, originality, Q2 status, or submission readiness.

## Source graph inspected

The active `log_tail_main.tex` source has exactly ten inputs, listed at
lines 56--65. The scan was limited to that main file and those active inputs;
standalone and blueprint files are not manuscript assertions.

The current main-source hashes are:

```text
4299bd0ee7e459de8e27bd2d0d399d4dfdeef0d5ddbb6aaa5572c8d21982f474  log_tail_main.tex
c9439629bd17a8ef7839bce9c9b4c0a9f23e9f1607519f415f5a7b9c659e1951  log_tail_codimension_two_escape_extension.tex
e5e94291ba3ee1b2de8a918725a791ec2c61fdc4671cee94534093a8eb695779  log_tail_anisotropic_fixed_codimension_extension.tex
```

## Scan and review

The following scan was run from `manuscript/r2_beta_phase`:

```sh
rg -n -i '\\b(first|novel|novelty|original|unprecedented|submission.ready|q2.ready|high.originality)\\b' \
  log_tail_main.tex log_tail_section.tex \
  log_tail_supercritical_microscopic_extension.tex \
  log_tail_bounded_coefficient_stability_extension.tex \
  log_tail_critical_asymmetric_tails_extension.tex \
  log_tail_logpower_critical_phase_extension.tex \
  log_tail_logpower_asymmetric_coefficient_extension.tex \
  log_tail_coefficient_oscillation_boundary_extension.tex \
  log_tail_two_sided_sign_ratio_criterion_extension.tex \
  log_tail_codimension_two_escape_extension.tex \
  log_tail_anisotropic_fixed_codimension_extension.tex
```

The active-source matches are all bounded:

* `log_tail_main.tex:33` says priority is incomplete and makes no firstness
  or submission claim;
* `log_tail_main.tex:92` says the finite comparisons do not establish
  originality or firstness; and
* `log_tail_main.tex:29` uses “corresponding evidence constant,” replacing
  the formerly discouraged “new evidence constant” phrase; and
* the anisotropic input uses `first` and `exactly` only as proof-order words,
  not as publication-priority claims.

No active input contains an affirmative `first`, `novel`, `novelty`,
`unprecedented`, `submission-ready`, `Q2-ready`, or high-originality claim.
Mathematical uses of “first” as proof order are not publication claims.

## Disposition

The language accurately retains R7 as `priority_unverified`. The direct
primary-source and provider ranking gates remain open; this scan is not a
substitute for either gate.

## Source-tag reconciliation

The anisotropic normalizer display is currently tagged `(34)`.  The current
hash above supersedes the pre-tag-repair hash in an earlier draft of this
audit.  This is a source-identification correction only; the statement,
scope, claim-language conclusion, and publication-status boundary are
unchanged.

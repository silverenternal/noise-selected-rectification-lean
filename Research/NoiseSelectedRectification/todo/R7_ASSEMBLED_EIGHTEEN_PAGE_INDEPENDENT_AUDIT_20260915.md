# R7 assembled eighteen-page independent audit

Date: 2026-09-15

Status: **passed for the current assembled-source mathematical consistency,
scope-language, and isolated double-build checks.** This is not a priority,
originality, firstness, Q2, submission-readiness, or publisher-format result.

## Object audited

The audit used the ten direct inputs of
`manuscript/r2_beta_phase/log_tail_main.tex` at lines 56--65. It reviewed the
scalar log-tail classification and stated coefficient refinements, the
fixed-codimension scalar family, and the assembled anisotropic extension.
No standalone or blueprint source was treated as an assertion of the active
manuscript.

The source release hashes are:

```text
4299bd0ee7e459de8e27bd2d0d399d4dfdeef0d5ddbb6aaa5572c8d21982f474  log_tail_main.tex
9bcb4a5bd8ecf2c91fed8c030c3dfa601aa88b04053f3155893b469bc8cb1f64  log_tail_section.tex
aa4fa91c8f08c3e3f459da749ad76ef893a066627e145087b653a44842b032fa  log_tail_supercritical_microscopic_extension.tex
12349ef085e2b444c9f5cd893a3380aaf463dbb4d85df42f276298823959b3d2  log_tail_bounded_coefficient_stability_extension.tex
850dc82d602ae0dcc5d23dac0a19158eb1f2384a25ba51bdd652d5a9e160d1b0  log_tail_critical_asymmetric_tails_extension.tex
5470e118e951bb9db4bb36276c1f7612c2b30231eb3f289c8d3e15c0094b6a96  log_tail_logpower_critical_phase_extension.tex
43a86644787b7fe68eda7547debd743bf3a8c6851d878f8c95ff29eee6283132  log_tail_logpower_asymmetric_coefficient_extension.tex
fa776ffa1e13454a9a42a020e86260426ef72513efff3bd5a4fdab18720421ba  log_tail_coefficient_oscillation_boundary_extension.tex
ed3cefa544cdd737ebb77c524b7a4e0ffc129a5edbf13bd973023b07f13bd436  log_tail_two_sided_sign_ratio_criterion_extension.tex
c9439629bd17a8ef7839bce9c9b4c0a9f23e9f1607519f415f5a7b9c659e1951  log_tail_codimension_two_escape_extension.tex
e5e94291ba3ee1b2de8a918725a791ec2c61fdc4671cee94534093a8eb695779  log_tail_anisotropic_fixed_codimension_extension.tex
```

## Adversarial mathematical checks

The extension correctly declares `X in R`, `Y in R^d` and restricts `d` to a
fixed finite positive integer. Its matrix change of variables is

```text
w = exp(-t^2/(2d)) A_s(t) y / epsilon,
dy = epsilon^d exp(t^2/2) |det A_s(t)|^-1 dw.
```

The Jacobian cancels the outer standard-Gaussian density, leaving exactly the
determinant weight times `phi_d(w) r_s(t,w)`. Integrating in `w` gives (34).
The singular bounds give the determinant bounds for `D_s` and

```text
tr(exp(S) (A_s^T A_s)^-1) <= d exp(S) / a0^2.
```

The inherited cutoff integrals give `D <= d^2 / (a0^(d+2) T)`. Above the
cutoff the Gaussian normal integral is at most
`exp(-d S/2) |det A_s|`, cancelling the determinant factor and giving
`J <= 2/T`. The normalized finite-measure comparison uses `I = B - D + J`.
Its interior density difference is bounded by `|B-I| + D`, and addition of
the clipped-tail mass `J` gives exactly the TV bound (35).

The scalar specialization `A_s=b_s I_d` recovers the preceding
fixed-codimension normalizer, cumulative coordinate, and TV bound. Scope
exclusions of varying dimensions and general noncompact fibres remain present.
No dimensional mismatch, missing determinant factor, normalization error,
broken reference, or unsupported implication was found in this review.

This review does not convert the conventional analytic proofs into Lean
formalization. The manuscript correctly says that current Lean material checks
restricted algebraic identities only, not its integrals, limits, or TV claims.

## Scope and claim-language checks

The abstract at lines 17--34 says priority comparison remains incomplete and
makes no firstness or submission claim. The scope paragraph at lines 47--54
confines the manuscript to displayed families and excludes NSR-S. The
primary-source section identifies its comparisons as bounded, non-exhaustive
hypothesis/conclusion checks. A scan of active source for `first`, `novel`,
`novelty`, `original`, `unprecedented`, `submission-ready`, `Q2-ready`, and
`high-originality` found no affirmative publication-status claim.

## Reproducibility

From `manuscript/r2_beta_phase`, this command was run twice into an isolated
output directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory=/tmp/nsr_r7_assembled_audit_20260915 log_tail_main.tex
```

Both passes exited successfully. The second log has no LaTeX/package warning,
undefined citation/reference, overfull/underfull box, rerun, fatal-error,
emergency-stop, or undefined-control-sequence diagnostic. Its only
`warning/error` text is package metadata (`infwarerr`), not a compiler
diagnostic. The isolated artifact is:

```text
9f69952ab76129b046a1230b98e9b4d4388bba50f03a375c385f531d72e74196  /tmp/nsr_r7_assembled_audit_20260915/log_tail_main.pdf
```

`pdfinfo` reports 18 A4 pages, PDF 1.7, and no encryption; `pdffonts` reports
all listed fonts embedded. Text extraction across pages 13--15 confirms the
anisotropic section, displays (34)--(38), and subsequent comparison section
are present in expected order.

## Disposition

The assembled 18-page R7 source passes this post-integration audit at the
stated hashes. Its mathematical claims remain limited to explicit
fixed-dimensional Gaussian families. Direct noncompact theorem comparison,
priority, current Q2-provider verification, and final release gates remain
open and are not discharged by this record.

# R7 eight-input release-level independent audit (2026-09-14)

Status: **the current eight-input, ten-page R7 source passes this scoped
mathematical, build, rendering, and claim-language audit.  It is not a
submission release.**  This record is an independent audit of the active
source, rather than evidence of mathematical priority, originality, Q2 rank,
journal acceptance, or a general noncompact-fibre theorem.  It intentionally
does not edit the shared execution ledger or readiness matrix.

## Frozen object and reproduction

The audited object is
`manuscript/r2_beta_phase/log_tail_main.tex`, with source SHA-256

```text
f73320946de4b6e13658de646e7655e3f92b456167341dda63ea2c61854aec84
```

It has exactly these eight `\\input` files, in this order:

1. `log_tail_section.tex`
   (`9bcb4a5bd8ecf2c91fed8c030c3dfa601aa88b04053f3155893b469bc8cb1f64`);
2. `log_tail_supercritical_microscopic_extension.tex`
   (`aa4fa91c8f08c3e3f459da749ad76ef893a066627e145087b653a44842b032fa`);
3. `log_tail_bounded_coefficient_stability_extension.tex`
   (`12349ef085e2b444c9f5cd893a3380aaf463dbb4d85df42f276298823959b3d2`);
4. `log_tail_critical_asymmetric_tails_extension.tex`
   (`850dc82d602ae0dcc5d23dac0a19158eb1f2384a25ba51bdd652d5a9e160d1b0`);
5. `log_tail_logpower_critical_phase_extension.tex`
   (`5470e118e951bb9db4bb36276c1f7612c2b30231eb3f289c8d3e15c0094b6a96`);
6. `log_tail_logpower_asymmetric_coefficient_extension.tex`
   (`43a86644787b7fe68eda7547debd743bf3a8c6851d878f8c95ff29eee6283132`);
7. `log_tail_coefficient_oscillation_boundary_extension.tex`
   (`fa776ffa1e13454a9a42a020e86260426ef72513efff3bd5a4fdab18720421ba`); and
8. `log_tail_sign_cesaro_criterion_extension.tex`
   (`d30261447c3c7462f8970bea7110aa8c3ede480b87fce05fa18a975ebe608cf9`).

From `manuscript/r2_beta_phase`, this audit ran:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|Citation|Reference|^!|Error)' \
  log_tail_main.log
pdfinfo log_tail_main.pdf
sha256sum log_tail_main.tex log_tail_main.pdf
pdftoppm -r 150 -png log_tail_main.pdf /tmp/r7_eight_input_release_audit_pages/page
git diff --check
```

Both TeX passes exited zero.  The diagnostic scan had no matches.  The
rendered object is a ten-page A4 PDF, 250590 bytes, whose SHA-256 in this
replay is

```text
4ff5e60d35c64d40f4558c7cbc229b963526231a89e86d5c5f21814332398129
```

PDF hashes are replay-instance evidence because pdfTeX embeds build metadata;
the source hash above is the stable source identity.  A 150-dpi contact sheet
of all ten pages was inspected.  It contains no blank page, clipping,
overlap, missing glyph, or unreadable theorem/proof block.  `pdffonts` shows
all used fonts embedded/subsetted, and `git diff --check` passed.

## Seven-ledger-claim traceability

`R7_MANUSCRIPT_CLAIM_LEDGER_20260914.md` has seven current claim rows.  The
following audit maps each one to the active source and its conventional and
independent evidence.  The fifth row deliberately covers two adjacent source
inputs: the even log-power phase proposition supplies its base cutoff law,
and the asymmetric proposition supplies its coefficient refinement.

| ledger claim | active source | independent proof/audit evidence checked | audit result |
| --- | --- | --- | --- |
| Three-regime exact classification | `log_tail_section.tex`, Theorem `thm:log-tail` | `R7_LOG_TAIL_MANUSCRIPT_PROOF_AUDIT_20260914.md` and its cited repair record | pass at the stated even Gaussian-family scope |
| Supercritical microscopic normal law | `log_tail_supercritical_microscopic_extension.tex`, Proposition `prop:log-tail-microscopic` | `R7_LOG_TAIL_SUPERCRITICAL_MICROSCOPIC_TV_AUDIT_20260914.md` | pass |
| Bounded positive normal-coefficient stability | `log_tail_bounded_coefficient_stability_extension.tex`, Proposition `prop:bounded-coefficient` | `R7_BOUNDED_NORMAL_COEFFICIENT_STABILITY_AUDIT_20260914.md` | pass |
| Critical asymmetric-tail stability | `log_tail_critical_asymmetric_tails_extension.tex`, Proposition `prop:critical-asymmetric` | `R7_CRITICAL_ASYMMETRIC_TAILS_AUDIT_20260914.md` | pass |
| Log-power phase and asymmetric-coefficient classification | `log_tail_logpower_critical_phase_extension.tex`, Proposition `prop:logpower`; `log_tail_logpower_asymmetric_coefficient_extension.tex`, asymmetric proposition | `R7_LOGPOWER_CRITICAL_PHASE_AUDIT_20260914.md`; `R7_LOGPOWER_ASYMMETRIC_COEFFICIENT_AUDIT_20260914.md` | pass |
| Bounded oscillation sharp boundary | `log_tail_coefficient_oscillation_boundary_extension.tex` | `R7_ESCAPE_COEFFICIENT_OSCILLATION_EVIDENCE_20260914.md`; `R7_ESCAPE_COEFFICIENT_OSCILLATION_INDEPENDENT_AUDIT_20260914.md` | pass: fixed Borel counterexample only |
| One-sided reciprocal Cesaro sign criterion | `log_tail_sign_cesaro_criterion_extension.tex` | `R7_ESCAPE_SIGN_CESARO_CRITERION_EVIDENCE_20260914.md`; `R7_ESCAPE_SIGN_CESARO_CRITERION_INDEPENDENT_AUDIT_20260914.md` | pass: one-sided sign marginal only |

The active extension statements agree in assumptions and conclusions with the
respective standalone/audited proof packages, after removing their standalone
preambles, equation numbering, and expanded explanatory steps.  In
particular, the current source retains the following material boundaries:

* the base and refined conclusions concern fixed explicit two-dimensional
  Gaussian-product models;
* the asymmetric critical and log-power laws retain positive global bounds
  and positive one-sided coefficient limits;
* the oscillation construction proves failure after removing a tail-limit
  hypothesis, but does not call that hypothesis necessary; and
* the Cesaro theorem is restricted to one varying sign branch, `eta <= 1`,
  and sign-marginal convergence, rather than a joint-TV criterion.

No active theorem/proposition makes a claim for arbitrary noncompact fibres,
arbitrary slowly varying coefficients, NSR-S posteriors, or unscaled joint
coordinates.

## Priority and release-language check

The abstract and primary-source section use scope-qualified language.  They
say that recovered comparison theorems do not directly instantiate the
displayed model, expressly say that priority is incomplete, and make no
firstness or submission claim.  The source also correctly says that its
release gates include a primary theorem table, a verified Q2 fit record, and
final publisher-format review.  Searches of the active source found no
unsupported use of `novel`, `new theorem`, `first`, `submission-ready`, or
`Q2-ready` as a research claim.

The claim ledger correctly inventories eight inputs and seven claim rows, and
its current source wording uses “corresponding evidence constant.”  Its
historical note mentioning an earlier “new evidence constant” is now a stale
description of a correction, not an active-source defect.

The only permissible route status remains `priority_unverified`.  In
particular, this passed source audit does not close the readable
theorem-level primary-source screen, recover a provider-returned current Q2
category/quartile, or perform publisher-specific formatting review.

## Shared-record consistency defects

These are traceability defects in shared release records, not defects in the
current mathematics or compilation.  This audit does not modify them.

1. `todo/05_execution_ledger.md` describes the current claim ledger as
   containing “six scoped claims” near its R7 claim-ledger entry.  The current
   ledger has seven rows and the active source has eight inputs.  That summary
   is stale.
2. `todo/Q2_SUBMISSION_READINESS_MATRIX_20260914.md` names the prior
   `R7_TEN_PAGE_RELEASE_LEVEL_INDEPENDENT_AUDIT_20260914.md` as the current
   independent-adversarial audit.  That earlier audit froze a seven-input
   revision before the Cesaro component.  Its seven covered components and
   the separate Cesaro audit support the underlying scoped proof claim, but
   the matrix needs this eight-input audit as its current release-level
   traceability record.
3. The matrix's final-package row links the older oscillation manuscript
   replay, even though the current eight-input object is identified by
   `R7_ESCAPE_SIGN_CESARO_MANUSCRIPT_REPLAY_20260914.md` and frozen here.
   The row remains correctly `open`, but its current-source citation should
   be updated when shared records are next reconciled.

## Decision

The current R7 eight-input source is **passed for its displayed exact-family
claims, reproducible ten-page build, and restricted release language**.  It
is **not submission-ready**.  The three shared-record corrections above and
the still-open primary-source, verified-Q2, and publisher-format gates remain
before any submission decision.

# R7 ten-page release-level independent audit (2026-09-14)

Status: **the current ten-page mathematical source passes the scoped
proof/build/claim-language audit; the release package is not yet releasable.**
This is an independent audit of the active R7 source, not a priority,
originality, Q2-ranking, acceptance, or submission claim.  It does not edit
the shared execution ledger or readiness matrix.

## Object frozen and replayed

Audited source:

```text
manuscript/r2_beta_phase/log_tail_main.tex
SHA-256 778a5200edc532b93661ba8c4cb13a4fefe07addeef671cc8910f9309795640d
```

The source inputs exactly these seven current components, in this order:

1. `log_tail_section.tex`;
2. `log_tail_supercritical_microscopic_extension.tex`;
3. `log_tail_bounded_coefficient_stability_extension.tex`;
4. `log_tail_critical_asymmetric_tails_extension.tex`;
5. `log_tail_logpower_critical_phase_extension.tex`;
6. `log_tail_logpower_asymmetric_coefficient_extension.tex`; and
7. `log_tail_coefficient_oscillation_boundary_extension.tex`.

The independent replay from `manuscript/r2_beta_phase` was:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdfinfo log_tail_main.pdf
sha256sum log_tail_main.tex log_tail_main.pdf
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|Citation|Reference|^!|Error)' \
  log_tail_main.log
```

Both TeX passes exited zero.  The diagnostic scan had no matches.  The result
is a ten-page A4 PDF, `246339` bytes, with SHA-256
`bdb09d808b55b135fa8ec585dc92479b2bb97c0ed696ec57229afc408e33deb3`.
All ten pages were rendered at 150 dpi and inspected in a page-contact sheet;
there is no visible clipping, overlap, missing glyph, or blank page.  `git
diff --check` passed on the audit replay.

## Statement, proof, and audit coverage

| active claim | source/proof alignment | independent evidence checked | result |
| --- | --- | --- | --- |
| Exact `alpha` three-regime classification | The normalizer, cutoff coordinates, and stated TV variables agree with the self-contained proof. | `R7_LOG_TAIL_MANUSCRIPT_PROOF_AUDIT_20260914.md` | pass at the exact even Gaussian-family scope |
| Supercritical microscopic normal law | The change `w=F_alpha/epsilon`, residual multiplier, and Scheffe step match the displayed conclusion. | `R7_LOG_TAIL_SUPERCRITICAL_MICROSCOPIC_TV_AUDIT_20260914.md`; relevant section of `R7_EXPANDED_MANUSCRIPT_PROOF_AUDIT_20260914.md` | pass |
| Bounded positive supercritical coefficient law | The `1/c` position reweighting and bounded-convergence/Scheffe argument match its stated Borel hypotheses. | `R7_BOUNDED_NORMAL_COEFFICIENT_STABILITY_AUDIT_20260914.md`; expanded audit | pass |
| Critical asymmetric-tail law | The factor one half on each signed square branch and reciprocal tail weights agree with the evidence normalizer. | `R7_CRITICAL_ASYMMETRIC_TAILS_AUDIT_20260914.md` | pass |
| Even log-power phase law | The three `eta` phases, adaptive cumulative coordinate, and tight branch are confined to the explicit coefficient. | `R7_LOGPOWER_CRITICAL_PHASE_AUDIT_20260914.md` | pass |
| Asymmetric bounded-coefficient log-power law (Proposition 6) | Equation (18) retains the signed-square factor and coefficient inside the square root; (20)--(21) have the reciprocal sign weights and the correct tight `1/c` density. | `R7_LOGPOWER_ASYMMETRIC_COEFFICIENT_AUDIT_20260914.md` | pass |
| Oscillating-coefficient boundary | The manuscript proves a counterexample for fixed `eta <= 1`, with a fixed Borel `c in [1,2]`, and states only nonconvergence of the sign marginal/joint-TV conclusion. | `R7_ESCAPE_COEFFICIENT_OSCILLATION_INDEPENDENT_AUDIT_20260914.md` | pass |

The new boundary correctly refers to Proposition 6: it deletes neither the
global coefficient bounds nor the `eta > 1` tight branch, and it explicitly
does **not** claim that one-sided limits are necessary for convergence.  No
claim in the active source turns a conventionally checked exact-family result
into a general noncompact-fibre, slowly-varying, NSR-S, or firstness theorem.

## Primary-source and priority-language audit

The manuscript characterizes Maslov--Fedoryuk, Chebotarev, Watanabe, Ievlev,
Schillings--Sprungk--Wacker, and Drasin as bounded comparisons of displayed
theorem scopes.  The checked records support that limited wording:

* `R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md` and
  `R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md` for the initial scalar
  comparisons;
* `R7_NONCOMPACT_NORMALIZED_LAPLACE_COMPARATOR_20260914.md` for the unique,
  positive-definite-minimum normalized-Laplace comparison;
* `R7_LOGPOWER_ASYMMETRIC_PRIMARY_COMPARATOR_20260914.md` for the Ievlev and
  Drasin theorem/page comparisons.

The active abstract and comparison section say that priority is incomplete
and make no firstness or submission claim.  This is accurate.  These finite
comparisons do **not** establish absence of a covering theorem, so the only
licensed route status remains `priority_unverified`.

## Release defects found

The following are documentation/assembly defects rather than defects in the
displayed mathematics.  They prevent this audit from clearing the final
release-package row in `Q2_SUBMISSION_READINESS_MATRIX_20260914.md`.

1. `manuscript/r2_beta_phase/README.md` calls the active object a
   “nine-page” manuscript, although the frozen replay is ten pages.
2. `R7_MANUSCRIPT_CLAIM_LEDGER_20260914.md` says that the active source has
   exactly six inputs and lists only six.  It omits the seventh active
   oscillation-boundary input and has no claim/audit row for that
   counterexample.  Thus the ledger is not a complete inventory of the
   compiled current manuscript.
3. `R7_Q2_JOURNAL_FIT_PROVIDER_PATH_AUDIT_20260914.md` describes the active
   comparison object as nine A4 pages.  Its rank-unverified conclusion is
   unchanged, but a final journal-fit record must identify the current
   ten-page source or an updated formatted manuscript.
4. The source says “the current manuscript release gate is completion of the
   primary theorem table.”  Under the controlling directive, a release also
   needs a current Q2 fit record and final claims/bibliography/format audit.
   The sentence should be narrowed to a remaining source-comparison gate so
   it cannot be read as the only release predicate.

## Residual external gates

After the four traceability corrections, the content still cannot be called
`submission_ready`: the closest-source screen is not sufficient for a
priority result, no provider-returned current Q2 category/quartile has been
retained, and publisher-format release assembly remains open.  These are
release gates, not evidence against the scoped proofs above.


# R2 beta-phase manuscript and TODO scope audit

Audit date: 2026-09-14. Status: **historical pre-repair scope audit; later
disposition applied below.**

Scope: independent read of `manuscript/r2_beta_phase/main.tex`, every `todo/R2_*BETA*` record, and `R2_NONCOMPACT_PHASE_ROBUST_EXTENSION_20260914.md`. This audit checks only whether current wording exceeds the current proof and review status; it makes no priority or publication decision.

## Verdict

The active manuscript is correctly limited to the literal Gaussian model `F_beta(x,y)=exp(-beta*x^2)y`. Its abstract excludes finite-tail and logarithmic-tail variants; its final scope section excludes NSR-S, general coarea, posterior selection, firstness, and submission-readiness claims. The literal constants and marginal-TV variables agree with the independently reviewed reductions. No algebraic counterexample was found in this pass.

At the time of this audit, the finite-tail and log-tail documents had proof
gaps and stale cross-file wording. The post-audit disposition below records
the repairs and independent audits that subsequently closed the exact
finite-tail and exact-log-tail proof atoms; neither route has cleared the
priority gate.

## Checks that passed

| artifact | result |
| --- | --- |
| `manuscript/r2_beta_phase/main.tex:21-30` | The title names a noncompact Gaussian *model*. The abstract claims only the literal three-regime result, excludes both extensions, and says priority is incomplete. |
| `main.tex:48-76` | The subcritical constant, critical `2/sqrt(pi)`, and supercritical beta-integral coefficient agree with `R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md:46-63`; the TV variables agree with `R2_NONCOMPACT_BETA_PHASE_SCALED_LAW_EVIDENCE_20260914.md:41-73`. |
| `main.tex:79-116` | The proof uses only the exact scalar reduction. Its three-region and Scheffe references match the evidence files and it does not portray analytic asymptotics as Lean checked. |
| `main.tex:118-176` | `iffalse` excludes finite-tail/log-tail candidate theorems from the PDF; the following section repeats that they are research tasks. |
| `R2_NONCOMPACT_PHASE_ROBUST_EXTENSION_20260914.md` | At audit time it was a candidate; its critical and supercritical TV laws are now independently audited at the stated finite-tail scope. |
| `R2_BETA_LOG_TAIL_CRITICAL_PHASE_20260914.md` | At audit time it retained candidate wording; the exact `a_alpha` family proof and its transition/pushforward repairs are now independently audited. |
| `R2_BETA_PHASE_LEAN_ATOMS_20260914.md:3-7,38-45` | Lean evidence is correctly confined to algebra and does not assert integral asymptotics or TV convergence. |

`pdflatex -interaction=nonstopmode -halt-on-error -output-directory /tmp/r2_beta_draft_audit main.tex` completed successfully on this revision.

## Historical required corrections

### 1. Ledger says "scalar models" although only the literal model has completed normalized laws

**Severity: material proof-status ambiguity.**

`05_execution_ledger.md:1178-1186` says that "the normalized escaping-law theorem is now complete for the scalar models." Its next entries, `1188-1203`, correctly say the finite-tail and log-tail scalar extensions are `proof_gap`. In context, plural "models" can include those unfinished models.

Replace the sentence with:

```text
the normalized escaping-law theorem is complete for the literal scalar
F_beta model; finite-tail and log-tail extensions remain proof_gap.
```

### 2. Primary-audit decision matrix retains an obsolete proof-completion condition

**Severity: material status conflict.**

`R2_NONCOMPACT_BETA_PHASE_PRIMARY_AUDIT_20260914.md:67` calls literal critical/supercritical normalized laws "a potentially stronger target" that "first need a complete conventional proof." The same file at `38-43` and `99-101`, the scaled-law record, the manuscript theorem, and the ledger at `1148-1154` say the literal marginal-TV proof is complete.

Replace that row with:

```text
| Critical and supercritical normalized-law limits | The literal-model
  marginal-TV proof is complete, but no retrieved checked theorem states these
  physical probability-law limits | A potentially stronger comparison target;
  it still requires dedicated theorem-level source comparison. |
```

The separate requirement that finite-tail and log-tail candidates need their transition-mass and pushforward-density repairs must remain unchanged.

### 3. Independent-review finding 4 describes wording no longer present

**Severity: audit traceability.**

`R2_BETA_PHASE_INDEPENDENT_PROOF_REVIEW_20260914.md:90-99` says the log-tail title/status calls the result a "complete alpha classification." The current candidate file is titled "candidate alpha classification" and marks itself proof-completion pending at lines 1-8 and 46. The candidate wording has been fixed, but the review record was not updated.

Change that finding to say the historical wording was corrected, while retaining this forward restriction:

```text
Keep every paper-facing title limited to the exact
a_alpha(x)=exp(-x^2/2)(1+x^2)^alpha family; it does not classify all q with a
similar tail, much less arbitrary fibres.
```

### 4. Make the manuscript's TV conclusion measure-specific

**Severity: minor clarity improvement, not a mathematical error.**

At `main.tex:64-67`, change "`X^2-L/beta` converges in total variation to the density" to "the law of `X^2-L/beta` converges in total variation to the probability measure with density." Apply the same editorial convention to the critical uniform sentence during copy editing.

The supercritical density, beta-integral normalizer, and radial change of variable remain algebraically consistent.

## Retained gates

* The finite-tail constants, including the one-half factor in its two-tail supercritical normalization, and both finite-tail TV laws have passed their independent audits at the stated finite-limit scope.
* The log-tail reductions recover the literal `alpha=0` result and its signed square-root density has the recorded exponent. The exact `a_alpha` family proof is complete and independently audited; no general-tail or priority conclusion follows.
* The primary audits remain `priority_unverified`. No recovered source licenses "first", "new", "high-originality", or `submission_ready`, and the active manuscript makes none of these claims.

After corrections 1--4, the literal manuscript remains a scoped, proof-reviewable model note. It stays outside the high-originality submission lane pending theorem-level primary-source comparison; extensions remain outside its main theorem until separately integrated under the same source gate.

## Post-audit disposition (2026-09-14)

This audit preceded the repair files. Its finite-tail critical-TV finding is
resolved and independently audited in
`R2_FINITE_TAIL_CRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md`; its log-tail
transition/pushforward finding is resolved for the exact `a_alpha` family by
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`; and the finite-tail
supercritical claim is resolved and independently audited in
`R2_FINITE_TAIL_SUPERCRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md`. The literal
manuscript continues to exclude all extensions, so no PDF-facing theorem was
promoted by this disposition.

# R7 exact log-tail manuscript integration plan

Status: **self-contained proof integrated and independently audited; not released.** This is a source-edit and
release plan for incorporating the exact-family result in
`manuscript/r2_beta_phase/log_tail_section_blueprint.tex` into a reviewable
paper. It does not promote R7 to `submission_ready`, establish priority, or
make the finite-tail supercritical extension part of the paper.

## Evidence admission decision

The following exact-family statements may be prepared for a manuscript:

| item | admissible evidence | manuscript scope |
| --- | --- | --- |
| Exact Gaussian reduction, fair sign, and normalizer | `R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`, (A)--(C), (L) | fixed independent standard Gaussian `X,Y` and `a_alpha(x)=exp(-x^2/2)(1+x^2)^alpha` |
| `alpha>1/2` evidence and `X`-marginal TV limit | proof repair; adversarial audit, “alpha > 1/2” | exact family only |
| `alpha<1/2` cutoff, evidence, and signed square-root TV limit | proof repair, (D)--(K); adversarial audit, “alpha < 1/2” | fixed `alpha`, no perturbation result |
| `alpha=1/2` `epsilon log log(1/epsilon)` evidence and sign--log-coordinate TV limit | proof repair, (L)--(Q); adversarial audit, “alpha = 1/2” | exact family only |

The audit passes the analytic statements, including normalizations and each
use of Scheffe. The correction of the fixed `t`-window sentence to `O(M/T)`
is already present in the repair record. The Lean module
`R2BetaLogTailLeanAtoms.lean` may be mentioned only as a calibration of
cutoff/exponent algebra; it is not evidence for an integral asymptotic or a
TV limit.

## Post-integration disposition (2026-09-14)

The required visible proof expansion was completed in
`manuscript/r2_beta_phase/log_tail_section.tex`, included by
`log_tail_main.tex`. `R7_LOG_TAIL_MANUSCRIPT_PROOF_AUDIT_20260914.md`
independently audited the self-contained manuscript proof and found the exact
family's normalizers, all three regimes, transition estimates, transformed
densities, and Scheffe prerequisites adequate at the stated scope. Two clean
`pdflatex` passes produce the four-page draft.

This closes only the self-contained-manuscript blocker. The source and
priority blockers below remain active: the audited draft is proof-review
eligible, `priority_unverified`, and not `submission_ready`.

## Required source edits

These edits must be made together in a dedicated manuscript revision. They
are deliberately not made by this plan.

| file | exact edit | acceptance condition |
| --- | --- | --- |
| `manuscript/r2_beta_phase/main.tex:21-30` | Replace the abstract with one that names both the literal quadratic-tail theorem and the exact logarithmic-tail family, while saying the result concerns an explicit Gaussian product model and makes no priority claim. Remove the obsolete sentence that calls the log-tail section held out pending independent audit: that audit now passes. | The abstract does not say “first”, “new”, “general”, “noncompact coarea”, “NSR-S”, “posterior theorem”, or “submission-ready”. |
| `main.tex:118-198` | Delete the entire stale `\iffalse ... \fi` finite-tail/log-tail block. Retain a short finite-tail sentence only if it says the supercritical finite-tail TV extension is outside the paper. | No hidden theorem remains as a competing or less rigorous version of the integrated theorem. |
| `main.tex:200-204` | Replace “The exact logarithmic-tail family ... remains outside this PDF” with the exact-family scope boundary from the blueprint. State that the separately audited finite-tail supercritical refinements remain outside the paper pending the primary-source gate. | The scope section agrees with the visible theorem. |
| `main.tex` after the quadratic-tail section | Insert `\input{log_tail_section}`. Create `manuscript/r2_beta_phase/log_tail_section.tex` from the blueprint only after the proof expansion below. Change its labels from `*-blueprint` to stable manuscript labels `sec:log-tail` and `thm:log-tail`. | One compiled, visible theorem has a unique label and no unpublished-TODO dependency. |
| `log_tail_section.tex`, proof | Replace the blueprint sentence referring readers to “equations (A)--(Q)” in a TODO record with a self-contained proof. Include the exact `K_L,D_L` reduction; the cutoff uniqueness/asymptotics; (i) dominated convergence and normalized-density Scheffe for `alpha>1/2`; (ii) regular-variation bulk, normalized relative strip, and outer-tail bounds for `alpha<1/2`; (iii) the `u=log(1+t)` Jacobian, `K_L=A+O(1)`, exact `R_L` density, and tail/relative-transition controls for `alpha=1/2`. | A referee can verify every claimed evidence and TV limit from the PDF without opening `todo/`. |
| `log_tail_section.tex`, source paragraph | Remove the three bracketed “mandatory source-comparison insertion” placeholders from the manuscript source. Add a neutral related-work paragraph only after the primary-source table below is complete. | No unresolved editorial placeholder or implied novelty assertion is visible in the PDF. |
| `README.md:7-15` | Update the build note to state that the exact log-tail section is included only in the integration revision after the proof and source gates below pass. | README build description matches the compiled source. |

The proof should preserve the strongest correct coordinate in each regime:
the signed pair `(sgn X, log(1+X^2)/log(1+T_L))` at `alpha=1/2`, and
`X/sqrt(T_L)` for `alpha<1/2`. Do not replace either TV assertion by weak
convergence. Do not add a joint `(X,Y)` limit.

## Bibliography and cross-reference strategy

`main.tex` currently has no citation or bibliography mechanism. Add one
consistent bibliography mechanism before adding related work. A minimal
reviewable option is `\begin{thebibliography}{99}` near the end of the
document; a `.bib`/BibTeX workflow is also acceptable if it is used for all
entries. The manuscript must cite only sources whose metadata and role have
been checked.

| proposed key | allowed manuscript use | required record before citation |
| --- | --- | --- |
| `MaslovFedoryuk1981` | related-work comparison: compactly supported, unnormalized logarithmic Laplace theorem; no direct instantiation of R7 | authors, title, *Math. Notes* 30 (1981), 880--883, DOI `10.1007/BF01140224`, and the checked Theorems 1--3/pages from `R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md` |
| `Chebotarev1983` | related-work comparison: compactly supported logarithmic asymptotics; no normalized-law conclusion | authors, title, *Math. Notes* 34 (1983), 620--625, DOI `10.1007/BF01141780`, and recovered Theorems 1--2/pages |
| `Temme1983` | limited comparison to finite-endpoint/simple-saddle uniform Laplace work, only if the cited theorem/page is recorded | complete bibliographic data and theorem/page comparison in the primary audit |
| `Watanabe2001` | background and scope-qualified comparison only: the recovered published Theorems 1--2 do not cover the exact R7 family at their displayed scope | retain the published-PDF hash, theorem pages, and comparison in `R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`; do not assert priority or novelty |
| `Scheffe` | optional standard reference for the density lemma | an exact, checked edition/page or a standard probability text already used consistently by the paper |

Do not cite a TODO evidence note as a mathematical reference. Its proof must
be transcribed into the manuscript. The related-work text must state only
the checked feature comparison: the recovered Maslov--Fedoryuk and
Chebotarev displayed theorems assume compact support and do not themselves
yield the stated R7 escape/TV conclusions. It must also state that this is
not an exhaustive priority determination.

## Proof-to-source traceability

Before release, add a private release checklist, not a theorem claim, mapping
each manuscript paragraph to the following evidence:

| manuscript component | conventional evidence | independent check |
| --- | --- | --- |
| exact reduction and all factors | proof repair opening identities | adversarial audit “Exact reduction and normalizations” |
| subcritical branch | proof repair `alpha>1/2` argument | adversarial audit corresponding branch |
| nonintegrable branch | proof repair (D)--(K) | adversarial audit corresponding branch |
| critical branch | proof repair (L)--(Q) | adversarial audit corresponding branch |
| comparator statements | R7 primary-text recovery | direct page/theorem records, not abstracts alone |

The existing Lean calibration can be listed in an internal reproducibility
appendix or repository note with its narrowly stated scope. It must not be
cited as formal verification of the analytic proof.

## Release blockers

1. **Self-contained proof blocker:** the current blueprint is not reviewable
   because it delegates the material transition estimates to TODO files.
   Close it by completing the proof-source edit above and having an
   independent line-by-line manuscript audit confirm all constants,
   normalized densities, and TV topologies.
2. **Primary-source blocker:** the May 2000 Watanabe author manuscript and
   the published 2001 Theorems 1--2 are read and non-including at their
   displayed scopes; the latter direct comparison is recorded in
   `R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`. The search is not
   exhaustive. Add further direct noncompact/minimum-at-infinity theorem
   comparisons. A non-inclusion table is not a firstness proof.
3. **Priority blocker:** no current evidence supports “first”, “novel”,
   “high originality”, or journal-fit language. The section stays
   `priority_unverified` even if the PDF proof is self-contained.
4. **Scope blocker:** finite-tail supercritical TV, perturbation stability,
   general tails, joint laws, and NSR-S remain outside the theorem. Their
   evidence cannot be silently folded into a title, abstract, conclusion, or
   claimed contribution list.
5. **Manuscript coherence blocker:** the title and introduction must explain
   why the literal beta theorem and the logarithmic-tail classification belong
   in one paper. If that narrative cannot be made precise, release the R7
   exact family as a separately titled scoped note instead of implying a
   general phase theorem.

## Required validation after integration

Run from `manuscript/r2_beta_phase` after the source edits:

```bash
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
! rg -n 'Overfull|Undefined|Warning:' main.log
! rg -n '\[Closest primary source|Mandatory source-comparison insertion|equations \(A\)--\(Q\).*TODO' main.tex log_tail_section.tex
rg -n 'priority|submission-ready' main.tex log_tail_section.tex
```

Then perform a fresh adversarial manuscript audit against
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md` and
`R2_BETA_LOG_TAIL_ADVERSARIAL_AUDIT_20260914.md`, and update the execution
ledger with either `passed` for the self-contained exact-family manuscript
node or `proof_gap` for a named missing proof paragraph. Run `git diff --check`
before recording any release state.

Until all five release blockers are closed, the correct disposition is:
**the exact-family analytic result is proved and independently audited;
manuscript integration and priority are incomplete; R7 is not
submission-ready.**

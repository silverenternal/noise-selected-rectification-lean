# One-week Q2 mathematics paper sprint (2026-09-14 to 2026-09-21)

## Delivery constraint

By 2026-09-21, produce the fastest defensible reviewable submission package
for one mathematics paper aimed at an appropriate Q2 journal: title, abstract, introduction,
precise main theorem, complete proof or explicitly separated conditional
result, bibliography, comparison table, and reproducibility appendix.

"High novelty" is an acceptance criterion, not a status that can be declared
in advance. A candidate may be described as original only after the
theorem-level primary-source audit below finds no theorem that subsumes its
assumptions and conclusion. If that audit fails, the route is narrowed or
retired and the next candidate becomes the lead.

## Operating standard for all subsequent TODO work

The binding admission, ordering, daily route-switching, and evidence rules
are in `07_q2_fast_submission_execution_constraint_20260914.md`. This
document remains the candidate and seven-day delivery plan; if the two files
appear to conflict, apply the stricter evidence gate.
`08_q2_fastest_submission_standard_amendment_20260914.md` additionally fixes
the fastest-submission task-selection standard for all remaining TODO work.

From 2026-09-14 through the submission decision on 2026-09-21, every new
research task is prioritized by its contribution to the fastest defensible Q2
mathematics submission. A task is eligible for active work only when it
supplies a paper-critical artifact: a precise theorem and finite proof DAG, a
complete analytic atom, a theorem-and-page-level primary-source comparison,
or a manuscript/reproducibility component.

Tasks that only expand the general NSR-S, global `G_q`, posterior-PDE, or OU
programme are deferred unless they unblock the selected theorem in this
seven-day window. Each task follows the local Tao workflow: blueprint, small
independently checkable atoms, conventional or kernel verification,
adversarial scope/priority audit, then ledger status.

The requested high-originality, firstness-supported Q2 outcome is an
acceptance criterion, not a calendar label. `submission_ready` requires a complete proof and a recovered
primary-source theorem table showing that no checked source subsumes the exact
joint statement. Otherwise record the strongest honest state, `narrowed` or
`retired`, and preserve the proof package for the next candidate.

The seven-day deadline is also a resource-allocation constraint: every TODO
item must name its R7-lead or R4-fallback predecessor and yield a same-day
reviewable proof, source, audit, manuscript, or submission artifact. Defer
general programme work and standalone formal wrappers until the final paper
decision unless they are an explicit dependency of the selected theorem. The
complete operational rule and final-state requirements are binding in
`07_q2_fast_submission_execution_constraint_20260914.md`.

## Retired first lead

Working title: *Higher-order contact selects degenerate minima under Gaussian
small noise*.

The first kernel-checked seed was the explicit theorem for
`r(x) = x^2 (x - 1)^4`: under a standard Gaussian prior, evidence in a fixed
quartic-contact cutoff divided by total evidence tends to one. Its Lean
endpoint is
`P2TwoContactGaussianSelection.tendsto_quarticCutoffEvidence_div_totalEvidence_one`.
The exact candidate theorem and atomic proof DAG are in
`R4_FINITE_CONTACT_SELECTION_PAPER_BLUEPRINT_20260914.md`.

This candidate is now retired as the high-originality paper lead. The
finite-contact theorem has a complete conventional proof and a compiled
working manuscript, but
`R4_FINITE_CONTACT_PRIMARY_PRIORITY_AUDIT_20260914.md` shows that it is a
finite combination of classical degenerate Laplace/Watson local laws. It may
remain a calibration, preliminary proposition, or appendix, but it cannot
satisfy the sprint's novelty gate.

## Active candidates and bridge

The R2 moving-slab line has closed its local lower-bound assembly: at one
fixed clean-stratum point it gives an actual prior residual-sublevel lower
bound of order `epsilon^normalRank`. It remains a supporting bridge because
its mechanism is conventional local geometric Laplace/coarea and it has no
global uniformity or selection conclusion.

The R7 exact logarithmic-tail family is the working proof lead: it has a
complete conventional proof, independent adversarial audit, and a recovered
comparison to the compact-support Maslov--Fedoryuk and Chebotarev theorems.
It remains `priority_unverified`: the displayed May 2000 Watanabe
author-manuscript theorems and the recovered 2001 journal Theorems 1--2 have
checked non-inclusion at their stated scopes, but further direct
noncompact/minimum-at-infinity comparators remain open. R4 coalescing contact
is the proof-complete fallback. A candidate must still exceed
fixed-parameter classical Laplace scaling and pass the theorem-level source
audit before it becomes an originality-led manuscript.

For the beta model, the literal three-regime law and the exact
logarithmic-tail classification are complete at the stated scalar scope. The
log-tail proof supplies an escaping normalized-law limit and the primary
comparison now excludes the recovered compact-support logarithmic theorems and
Watanabe journal Theorems 1--2. The next target is a further direct
minimum-at-infinity or noncompact normalized-Laplace comparator. The critical
logarithmic factor alone is not a
novelty claim.

The coalescing candidate now has complete scalar proofs of T1, T2, M1, and
T3, assembled in `manuscript/r4_coalescing_contact/main.tex`. It is the
current manuscript vehicle because it includes both a compact transition law
and the separated-coalescing matching theorem. Its priority gate remains
unpassed; the draft must not be treated as a high-originality Q2 submission
until a recovered theorem-level comparison rules out subsumption.

`R4_COALESCING_CONTACT_TRANSITION_CANDIDATE_20260914.md` now supplies a
concrete transition blueprint. Its exact double scaling is promising, but the
initial audit already identifies Temme and Bleistein uniform-asymptotic
precedents without recovered theorem text. It remains `priority_unverified`
and cannot be used as a high-originality submission claim.

## Seven-day gates

| Date | Gate | Required artifact | Fail/retire rule |
|---|---|---|---|
| Sep 14 | Statement blueprint | `manuscript/` theorem skeleton, hypotheses, proof DAG, examples and counterexamples | The finite-contact R4 statement is complete but retired as routine; select a stronger R2 or coalescing-contact statement |
| Sep 15 | Priority gate | Primary-source theorem table with pages/theorem numbers for uniform degenerate Laplace, coalescing minima, noncompact small-noise laws, singular learning, and stratified minima | A source subsumes the exact proposed theorem: change theorem or retire novelty claim |
| Sep 16 | Analytic core | Complete proof of one selected candidate theorem, including all uniformity and normalized-law steps; Lean atoms where the library supports them | Any unproved lemma must be visible as an assumption, never hidden in prose |
| Sep 17 | Strength gate | A result unavailable from the explicit polynomial seed, with rigorous comparison to the closest retrieved theorem | Only rephrasing classical monomial Laplace asymptotics: switch to a narrower note or retire |
| Sep 18 | Draft completeness | Full draft with proofs, examples, limitations, and comparison section | Missing proof of the stated main theorem blocks submission status |
| Sep 19 | Independent audit | Recheck every citation, theorem implication, and Lean/reproducibility appendix; resolve scope overclaims | Any unresolved source comparison removes "first" and "high novelty" language |
| Sep 20--21 | Submission package | Journal-fit shortlist, formatted source, cover-letter facts, reproducibility commands, and final claim ledger | Mark only `submission_ready` if all prior gates have evidence |

## Non-negotiable acceptance criteria

1. The main theorem is stronger than the existing explicit
   `x^2 (x-1)^4` calculation and has a complete proof.
2. The novelty table cites primary sources and compares hypotheses and
   conclusions theorem by theorem; search snippets and abstracts do not pass.
3. The draft states all exclusions: it is not a general NSR-S posterior
   theorem, does not settle global `G_q` control, and does not claim a general
   coarea/disintegration result unless separately proved.
4. Every Lean theorem cited as formal evidence passes the trusted-boundary
   audit, and every nonformal analytic lemma has a conventional proof in the
   manuscript.
5. `05_execution_ledger.md` records the final decision as
   `submission_ready`, `narrowed`, or `retired`; the status must match the
   evidence rather than the calendar.

## Parallel work allocation

* Literature/priority: recover primary theorem pages for uniform degenerate
  Laplace/coalescence and noncompact small-noise asymptotics; maintain the
  exact implication table.
* Analytic lead A: complete compact-uniform evidence and total-variation
  proof for the coalescing-contact transition, including separated-end matching.
* Analytic lead B: turn the beta-phase calculation into a self-contained
  theorem, then test its generalization boundary against primary sources.
* Formal/reproducibility lead: formalize reusable scaling and inequality
  atoms, maintain trusted-boundary coverage, and keep a runnable appendix.
* R2 bridge: retain the local rank-power theorem as a scoped geometric lemma
  and search only for a stronger nonclassical extension.

All four tracks follow the local Tao/blueprint protocol in
`TAO_WORKFLOW_ALIGNMENT_20260912.md`: blueprint first, atomic proof,
kernel or conventional proof check, source audit, and ledger update.

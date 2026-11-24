# Q2 fastest-submission execution constraint (2026-09-14 to 2026-09-21)

## Binding objective

The delivery and task-selection standard is further specified by
`08_q2_fastest_submission_standard_amendment_20260914.md` and controlled for
resource allocation by `12_q2_fastest_submission_operating_amendment_20260914.md`.
Where they affect task priority, apply the later controlling amendment and
retain all cumulative proof, source, audit, and claim-language gates.

Within seven calendar days, deliver the fastest defensible reviewable
mathematics submission package targeted at a suitable Q2 journal. The package must contain a title,
abstract, introduction, exact main theorem, complete proof (or an explicitly
labelled conditional statement), primary-source comparison table,
bibliography, reproducibility appendix, and a final claim ledger.

The intended outcome is a theorem with substantial, demonstrable originality
and a defensible firstness claim. These are the binding quality standard for
all subsequent TODO work, rather than aspirational labels. Originality and
firstness are evidence-gated conclusions: they
may be stated only after readable primary theorem text, page/theorem locators,
and a hypothesis/conclusion comparison establish that no checked source
subsumes the exact joint result. A search gap, a new Lean file, a manuscript
draft, or the amount of work completed does not establish priority.

## Fast-route hard constraint

This is the controlling constraint for subsequent TODO work through the
submission decision on 2026-09-21. The project is to produce, within that
week, the strongest defensible Q2-targeted mathematics-paper package that the
evidence supports. The target is a theorem with substantial originality and a
firstness-supported contribution, but neither the calendar nor the amount of
formalisation may substitute for the proof and primary-source gates needed to
make those claims.

Every active item must name the R7 lead or R4 fallback dependency it advances
and deliver a same-day reviewable artifact: an exact theorem/proof-DAG node, a
complete checked proof atom, a theorem-page comparison, an independent audit,
or a manuscript/submission component. Defer programme-expansion, wrapper
formalisation, and exploratory work whose result is not a named predecessor
of that package. A task may resume only after its connection to the selected
theorem and its required evidence artifact are recorded.

At the final gate, `submission_ready` requires all of: a complete proof,
independent adversarial audit, readable primary theorem pages with explicit
hypothesis/conclusion non-subsumption analysis, a complete manuscript, and
reproducibility/journal-fit materials. Otherwise the ledger must use
`narrowed` or `retired`; it must not promise a Q2 acceptance, assert priority,
or describe the result as first.

## Task admission and ordering

Every new TODO item through the final decision must serve one active paper
route and produce one of these artifacts:

1. a precise statement, finite proof DAG, example, and falsification test;
2. a complete independently checkable analytic or formal proof atom;
3. a primary-source theorem comparison with stable locator and explicit
   inclusion/non-inclusion reasoning; or
4. a manuscript, bibliography, journal-fit, or reproducibility component.

Prioritise by the shortest dependency path to a defensible, sufficiently
original Q2 submission:

1. repair a material proof gap in an active candidate;
2. recover and compare the closest primary theorem text;
3. prove a theorem-strengthening atom that survives the comparison;
4. integrate only passed atoms into the manuscript and submission package.

A route that becomes routine under a recovered theorem is retired as the
high-originality lead immediately, even if its proof and draft are complete.
Conversely, a narrow exact-family theorem may remain active where its proof is
complete and the remaining comparison has a concrete, recoverable path. The
calendar does not relax proof, source, or originality gates.

General NSR-S, G1/G2, PDE, and OU tasks remain deferred unless their exact
output is a named predecessor of the selected paper theorem. A task without
one of the four artifacts above is recorded as deferred rather than worked as
paper-critical research.

## Fast-publication operating rule

For the remainder of this sprint, the standard for every TODO decision is the
fastest defensible Q2 mathematics submission, rather than maximal programme
coverage or formalisation volume. Before work begins, its atom must record:

1. the exact R7 or R4 dependency and manuscript section it advances;
2. the same-day deliverable and the command, proof review, or source locator
   that will check it;
3. the nearest known obstruction or comparator, together with a falsification
   test; and
4. the next decision point at which it will be integrated, narrowed, deferred,
   or retired.

Order admissible atoms by proof-criticality, time to independently checkable
completion, and ability to strengthen a source-comparison-resilient theorem.
When those criteria conflict, prefer the atom that removes the earliest
material proof or primary-source gate. A local calculation, Lean calibration,
or numerical diagnostic may support this decision, but does not by itself
justify manuscript novelty, firstness, journal suitability, or submission
status. Record an early negative result promptly and reallocate to the next
admissible predecessor; do not retain an unintegrable exploratory branch as
paper-critical work.

## Daily gates and route switching

| Deadline | Required decision artifact | Route rule |
|---|---|---|
| 2026-09-15 | Candidate theorem table: exact joint claim, proof DAG, nearest sources, and a source-retrieval log | Retire or narrow any route whose checked source subsumes it. |
| 2026-09-16 | Complete proof of the lead theorem, with every nonformal step written conventionally and every Lean claim audited | A remaining material gap makes the route conditional only; switch the paper lead if another route is complete. |
| 2026-09-17 | Strength comparison against the closest recovered theorem, including a concrete example excluded by that theorem | A merely fixed-parameter or classical restatement is not the lead. |
| 2026-09-18 | Full draft: theorem, proof, examples, limitations, and comparison section | Missing proof blocks `submission_ready`. |
| 2026-09-19 | Independent adversarial audit of proofs, citations, scope, and reproducibility | Any unresolved priority question removes firstness and high-originality wording. |
| 2026-09-20--21 | Journal-fit shortlist, formatted sources, reproducibility commands, and final ledger state | Mark `submission_ready` only if all prior gates pass; otherwise record `narrowed` or `retired`. |

## Evidence and workflow requirements

Follow `TAO_WORKFLOW_ALIGNMENT_20260912.md` for every active atom:
blueprint, atomised proof DAG, independent conventional or kernel check,
adversarial scope/priority audit, then ledger update. Independent atoms may
run in parallel. Parent gates may not be promoted from a child proof.

For Lean evidence, run the relevant build and trusted-boundary audit before
calling an atom passed. For analytic evidence, expose the exact transformed
density/normaliser, limiting argument, and all transition/tail estimates that
the claimed convergence needs. Record the command or source locator in the
atom's evidence file.

## Current decision state

R4 coalescing contact is analytically complete but `priority_unverified`.
R7 beta phase has a proved literal-model law, independently audited finite-tail
critical and supercritical TV atoms, and an independently audited exact
log-tail-family law. The recovered Maslov--Fedoryuk and Chebotarev theorems,
the displayed May 2000 Watanabe author-manuscript theorems, the recovered
Watanabe 2001 journal Theorems 1--2, and one single-mode normalized-Laplace
theorem do not directly subsume the exact family at their checked scopes.
Further noncompact comparisons remain open.
Neither route is
presently `submission_ready`. The next lead is selected only by the daily
evidence gates above.

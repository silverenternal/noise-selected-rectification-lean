# Q2 high-originality one-week requirement (2026-09-14 to 2026-09-21)

## Controlling requirement

For the remainder of this one-week sprint, the required outcome is one
reviewable mathematics-paper package aimed at a verified suitable Q2 journal,
whose selected main result has a substantial mathematical contribution and a
high-firstness claim that is supportable at theorem level. This requirement
controls the selection, ordering, and retirement of all remaining TODO work.
It supplements `08_q2_fastest_submission_standard_amendment_20260914.md` and
`09_q2_one_week_delivery_contract_20260914.md`; where wording differs, apply
the stricter proof, source, and reproducibility condition.

The deadline is 2026-09-21. It requires delivery of the strongest paper
package the evidence permits by that date. It does not itself establish that
a theorem is new, first, suitable for a particular journal, or ready to
submit. Those are conclusions earned at final review.

## High-originality admission standard

An active paper theorem must have all of the following before it can remain
the lead after its next route-decision date:

1. an exact statement that goes beyond a fixed-parameter calibration or a
   direct restatement of a standard local Laplace, Tauberian, or uniform
   asymptotic formula;
2. at least one concrete strength feature that is material to the theorem,
   such as a normalized limiting law in total variation, a sharp phase or
   transition classification, an explicit noncompact escape mechanism, or a
   source-excluded stability/necessity boundary;
3. a complete conventional proof, with every analytic transition, tail, and
   normalization estimate stated in the manuscript or cited to a checked
   internal proof artifact;
4. an independent proof audit and reproducible build; and
5. a primary-source comparison table containing readable theorem/page
   locators and a hypothesis-by-conclusion non-subsumption analysis for every
   closest recovered comparator.

The final paper must make the actual contribution easy to evaluate: a main
theorem, a sharp or separating example, the exact scope boundary, and a
comparison section. A collection of individually correct Lean atoms,
numerical experiments, search gaps, or engineering effort cannot satisfy
this standard on its own.

## Route and task rules

R7 logarithmic-tail remains the lead and R4 coalescing-contact remains the
fallback only while each has a recorded path through every item above. Every
new TODO task must name its R7/R4 dependency, manuscript location, same-day
artifact, nearest falsifying source or counterexample, and decision date.
Admit only proof, primary-source, independent-audit, manuscript, journal-fit,
or reproducibility tasks that remove an earliest unresolved gate. Defer all
other programme expansion until the final route decision.

When a recovered source subsumes a candidate's exact conclusion, retire that
candidate as the high-originality lead immediately and narrow the statement
or allocate the next task to the other route. When a source comparison is
incomplete, retain `priority_unverified`; do not use `first`, `novel`,
`highly original`, or `submission_ready` in the manuscript, metadata, or
submission materials.

## Sep 21 final decision

Mark the package `submission_ready` only when the repository contains the
complete proof and examples, compiled manuscript, independent proof/citation
audit, theorem-level primary-source non-subsumption table, reproducibility
replay, and a current journal-fit check showing the selected target is Q2 by
the ranking system and year being relied on. Otherwise record `narrowed` or
`retired`, preserve the evidence, and do not represent the sprint objective
as achieved.

All work follows `TAO_WORKFLOW_ALIGNMENT_20260912.md`: finite blueprint,
atomic proof, independent check, adversarial source comparison, and ledger
update. A child result never promotes a parent gate or establishes priority.

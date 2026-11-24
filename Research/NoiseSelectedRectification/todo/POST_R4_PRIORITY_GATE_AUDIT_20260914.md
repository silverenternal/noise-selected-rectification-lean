# Post-R4 priority-gate audit (2026-09-14)

Status: **audit only; no mathematical claim is promoted by this file.**

This is an independent review of the unfinished `00 -> 05` work after the
R4 coalescing-contact scalar package was completed.  Its purpose is to choose
the next *defensible* one-week-paper action, not to infer novelty from an
unfinished literature search.  It does not alter `05_execution_ledger.md` or
`06_one_week_q2_paper_sprint_20260914.md`.

## Audit basis and decision rule

The phase order and authoritative parent statuses are those in
`FINAL_GATE_CHECKLIST_20260912.md`: G0 is passed; G1-1/G1-2 and G2-1/G2-2/
G2-3 are in progress; G3-1/G3-2/G4-1 are blocked; N0/N4/N5 are completed,
N1/N2 are in progress, and N3/N6 are pending.  The sprint adds a stricter
filter: a task is active only if it produces a candidate theorem, complete
proof, theorem/page-level primary comparison, or reproducible manuscript
component (`06_one_week_q2_paper_sprint_20260914.md`, “Operating standard”).

Accordingly, a result below is called **closed** only when its stated local
artifact exists and its own evidence supplies the required proof/check.  A
route is called **retired as a high-originality lead** only where a source
audit positively supports that decision.  `priority_unverified` is neither a
positive novelty result nor an instruction to retire the mathematics.

## Current highest-value nodes

| Rank | Node and current state | Evidence and dependencies | Audit decision for this sprint |
| --- | --- | --- | --- |
| 1 | R4 coalescing contact: analytic draft complete; `priority_unverified` | `R4_COALESCING_CONTACT_SUBMISSION_READINESS_20260914.md` marks the theorem, conventional proofs, source build, and Lean algebra calibration passed.  It marks theorem-level primary comparison and novelty blocked.  `R4_COALESCING_CONTACT_PRIMARY_PRIORITY_AUDIT_20260914.md` has read Temme (1983/1985), Bleistein (1968), and one nondegenerate normalized-law comparator, but leaves permanently degenerate/multiple-minimum comparators unresolved. | **Keep as the leading manuscript vehicle, but do not close the priority gate.**  The one direct high-value node is a finite source-comparison table for permanent degeneracy, coalescing minima, and normalized laws.  Its deliverable is an adverse or non-inclusion decision with theorem/page locators.  It cannot be replaced by further scalar algebra, because T1/T2/M1/T3 are already recorded as proved. |
| 2 | R2 noncompact beta phase: literal-model evidence and marginal-TV theorems proved; `priority_unverified` | `R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md` supplies the three evidence regimes. `R2_NONCOMPACT_BETA_PHASE_SCALED_LAW_EVIDENCE_20260914.md` explicitly states and proves the subcritical, critical, and supercritical **marginal** TV limits. The recovered Maslov--Fedoryuk and Chebotarev theorem texts, the displayed May 2000 Watanabe author-manuscript theorems, and one normalized-law comparator have checked scope boundaries; published-Watanabe equivalence and further direct noncompact comparators remain open. | **Keep the priority gate unverified.** The remaining direct task is a source comparison for the already-proved literal marginal theorem and its exact log-tail extension. This is a documentation/status closure, not evidence of originality or a general nonproper theorem. |
| 3 | R4 finite isolated contacts: retired high-originality lead | `R4_FINITE_CONTACT_PRIMARY_PRIORITY_AUDIT_20260914.md`, the sprint file’s “Retired first lead”, and the ledger’s “R4 finite-contact paper-lead decision” agree that fixed finite contacts are a conventional combination of degenerate Laplace/Watson local laws.  `manuscript/r4_finite_contact/main.tex` and its proof remain available. | **Closed/retired already.**  No more lead-paper effort should be assigned.  It remains usable only as a calibration, example, or appendix, with no firstness wording. |
| 4 | R2 clean-stratum moving-slab rank-power: local theorem passed; no paper novelty gate | `R2CleanStratumLocalSublevelPower.lean` is registered in the current N6 status check and proves only a fixed-clean-stratum local lower sublevel-mass law.  `R2_PRIMARY_SOURCE_INNOVATION_AUDIT_20260914.md` identifies its mechanism as conventional local geometric Laplace/coarea.  It depends on a fixed local witness and has no uniform cover, upper law, allocation, or selection conclusion. | **Retire as a one-week high-originality lead; retain as a supporting lemma.**  This is a scope decision, not retirement of its proved local statement.  The remaining global G2 dependencies are too broad to meet the sprint criterion. |
| 5 | G1/G2 general NSR-S bridge: in progress | `FINAL_GATE_CHECKLIST_20260912.md` records missing literal `G_q` translation/budget (G1-2), global fibre/coarea and cross-cell charge (G2-1), physical tail domination (G2-2), and final posterior assembly (G2-3).  `N6_INTRINSIC_R2_STATUS_CHECK_20260914.md` confirms the newer local atoms do not supply those bridges. | **Defer from the one-week paper lead.**  Do not mark the programme retired or blocked: these are real parent dependencies with specified open interfaces.  A direct one-week task is admissible only if it is a theorem-page comparator for G1-1 or a sharply isolated counterexample that changes a stated G1/G2 assumption. |
| 6 | G3 posterior PDE and G4 OU: blocked | The final checklist marks G3-1/G3-2 and G4-1 blocked on the upstream static G2 theorem plus distinct limit/operator obligations.  The ledger’s supporting finite-noise and scalar OU atoms do not discharge them. | **Sprint-defer.**  The blocks are correctly recorded, and no current evidence supports an additional retirement decision for the long programme.  They have no finite dependency path to the proposed one-week submission package. |

## Immediate closure and retirement recommendations

The following are the highest-value *status* actions that can be taken
without asserting any new theorem.

1. In the next permitted shared-ledger edit, record R2 beta’s literal
   marginal normalized-law subnode as `passed` and replace the obsolete
   “prove normalized law” action in its source audit with “compare the
   existing theorem against recovered sources.”  The evidence is the complete
   proof in `R2_NONCOMPACT_BETA_PHASE_SCALED_LAW_EVIDENCE_20260914.md`; this
   does not pass its priority gate.
2. Record the R2 clean-stratum rank-power route as `retired_as_sprint_lead`
   (or equivalent scoped status) rather than leaving it in competition with
   R4/R2-beta.  The retained mathematical result is precisely the local
   lower-bound theorem; its global prerequisites show why it is not a paper
   lead.
3. Preserve R4 coalescing as `analytic_complete_priority_unverified`, not
   `submission_ready`, `retired`, or “high novelty”.  Its next atomic task is
   source recovery rather than a proof repair.  A source that subsumes the
   exact joint package would then justify retirement or a narrower theorem;
   no such conclusion follows from the current incomplete comparator set.

## Dependency-respecting next work

The shortest valid dependency chain for a submission decision is:

```text
R4 T1/T2/M1/T3 proof draft (passed)
  -> primary theorem/page comparison for permanently degenerate coalescence
  -> bibliography and hypothesis/conclusion table
  -> independent proof/citation audit
  -> submission-ready OR narrowed/retired decision
```

For beta the comparable chain is:

```text
literal evidence and marginal-TV proofs (passed)
  -> recover Maslov--Fedoryuk/Chebotarev/Watanabe theorem pages
  -> compare exact noncompact escape hypotheses and conclusion
  -> decide whether a literal-model note is narrowed/retired/eligible
```

Neither chain authorizes promotion of G1, G2, G3, G4, N1, N2, N3, or N6.
The completed build/trusted/coverage checks in
`N6_INTRINSIC_R2_STATUS_CHECK_20260914.md` validate registered Lean atoms;
they do not validate the nonformal priority decisions above.

## Negative finding

No current uncompleted `00 -> 05` parent gate can be honestly closed from the
R4 or beta evidence.  The only immediately closable item found is the
already-proved beta **literal marginal normalized-law** analytic subnode;
the only new retirement recommended is its competitor role for the local R2
moving-slab bridge.  This preserves the project’s stated distinction between
local kernel-checked atoms, analytic proofs, source priority, and global
NSR-S conclusions.

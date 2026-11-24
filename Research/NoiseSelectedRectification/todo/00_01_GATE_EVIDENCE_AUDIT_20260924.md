# Phase 00/01 gate evidence audit — 2026-09-24

Status: **preceding-stage archival audit; excluded from the active second-stage N1/G2 gate.**
This note preserves the old frozen baseline, claim/source comparison,
priority, and submission evidence as four historical questions.  It does not
update or constrain the active second-stage ledger, backlog, phase matrix, or
submission-readiness assessment.

## Replay command

From the Lake repository root:

```sh
python3 scripts/NSRPhase00_01Audit.py
```

The script fails only when the locally decidable frozen-package integrity
check fails.  A zero exit does **not** mean that historical priority or a
journal submission has been verified.  Those fields are printed separately
as `source_limited`, `priority_unverified`, and `submission_unverified`.

The 2026-09-24 replay established:

- `HEAD` and the recorded frozen commit are both
  `2825f90077feeaa2dc9e02c40b3291dd60ff588a`;
- all five files in `manuscript/submission_package` match both their recorded
  SHA-256 values and the blobs at that commit;
- all six named G1 comparator audit records exist;
- the separate singular-learning/Laplace item now has a versioned, locally
  archived Watanabe 2022 primary audit with exact named-theorem/page/equation
  locators and all four implication directions;
- the locally archived Minea--Păltănea and Watanabe primary artifacts match
  their recorded SHA-256 values;
- no receipt-named file was found under `manuscript/` or `output/`; and
- the archived preceding-stage QTDS submission checklist contained 25
  unchecked items at this snapshot.

The receipt filename scan is only a repository inventory.  It cannot prove
that no receipt exists outside the repository.

## Gate findings

| Question | Evidence-backed status | Exact finding |
| --- | --- | --- |
| Frozen baseline identity | `passed` | The JMAA-labelled package and its exact commit are byte-reproducible locally. |
| Historical full-tree/TeX replay | `passed_recorded`, not rerun by this audit | `G0_reproducibility_log.md` records clean builds. This audit checks package identity, not a new clean-checkout build. |
| Actual JMAA submission event | `submission_unverified` | No journal receipt, manuscript identifier, confirmation page, confirmation email, or portal export is identified in the local evidence. The commit subject and directory name prove package preparation only. |
| Archived QTDS upload readiness | `blocked_author_actions` | Historical only: `manuscript/README.md` said not to submit before the author-side steps; `manuscript/submission/SUBMISSION_CHECKLIST.md` had 25 unchecked items. This row is excluded from the second-stage gate. |
| Six named theorem-scope comparator rows | `passed_scoped` | Xu/CoCoS, Cottom--Olsson, Ievlev, Barbe, Léger--Vialard, and Minea--Păltănea each have a theorem-scope audit and an implication disposition. |
| Singular-learning/Laplace objective row | `passed_scoped` | Watanabe arXiv:2211.10049v1 is archived and hash-replayed. The compact analytic setup is on printed p. 9; its unnumbered named Hironaka Resolution Theorem and equations (28)--(29) are on printed p. 10; (38), (44)--(45), (48)--(50), and (52)--(53) are respectively on printed pp. 15, 16, 17, and 18. These supply exact locators for a four-direction NSR-S comparison. |
| Independent local replay of all named primary sources | `source_limited` | Minea--Păltănea and Watanabe primary bytes are present and hash-replayable. The other audits record hashes and line/page findings but do not retain the corresponding primary bytes in the current tree. |
| `G_q` versus atlas-majorant obligation | `in_progress`; the original wording needs narrowing | `G1_2_LITERAL_TRANSLATION_STATUS_20260913.md` records that unrestricted “there exists a summable envelope” can be made equivalent by definition. `G1_2_MINEA_MAJORANT_TRANSLATION_EVIDENCE_20260913.md` disproves a fixed physical pointwise Gaussian majorant, but does not separate literal `G_q` from every rescaled-normal or cell-integral certificate. The live obligation is the typed implication from literal F-side `G_q` and allocation geometry to the exact physical cell budget consumed downstream. |
| Historical priority / firstness | `priority_unverified` | A bounded set of six theorem comparisons is neither an exhaustive search nor a dated priority proof. It supports scoped non-subsumption statements only. |
| Full G1 gate | `in_progress` | The named comparator rows, including the singular-learning/Laplace row, pass at their stated scopes, but G1-2 and priority remain open; therefore Phase 01 is not globally passed. |

## Claim/source comparator boundary

The six rows support the following statement:

> In the inspected theorem versions and passages, none of the six displayed
> results states the complete NSR-S target consisting of a noncompact,
> countable or mixed-codimension physical allocation, a derived literal
> `G_q` budget, and the corresponding normalized ambient posterior law.

They do not support any of the following stronger statements:

- no earlier or simultaneous paper proves the target;
- the target is historically first;
- every version, appendix, citing paper, thesis, or non-English source was
  searched;
- a project-local Lean theorem is itself a new theorem in the literature; or
- R4 or R7 inherits priority from the NSR-S comparator table.

The Watanabe/singular-learning row uses the source's literal unnumbered label
“Hironaka Resolution Theorem” on printed p. 10, preceded by its compact
analytic setup on p. 9, plus exact equation locators. This satisfies the
theorem-level locator requirement without inventing a theorem number.

R4 coalescing-contact and R7 critical-escape claims require their own exact
claim tables.  Their current manuscript wording `priority_unverified` is the
correct status until those tables are source-complete.

## Source-limited rows and closure tests

| Row | Current local byte evidence | Closure test |
| --- | --- | --- |
| Minea--Păltănea | PDF, extracted text, and CDX record present; hashes pass | Already locally replayable; re-audit only if the claim or cited theorem changes. |
| Xu/CoCoS | audit record plus recorded archive hash; archive bytes absent | Archive the exact inspected version, verify its hash, and replay the cited theorem/appendix lines. |
| Cottom--Olsson | audit record plus recorded archive hash; archive bytes absent | Archive the exact inspected version, verify its hash, and replay the assumption/theorem locators. |
| Ievlev | recovery audit records v1 PDF/HTML/source/OAI hashes; those recovered bytes are absent | Archive the four exact v1 artifacts and replay PDF pp. 5--8 and 21--22 or the corresponding HTML anchors. |
| Barbe | audit record plus recorded archive hash; archive bytes absent | Archive the exact inspected source and replay Theorem 5.1/Corollary 5.3. |
| Léger--Vialard | audit record plus recorded v1 archive hash; archive bytes absent | Archive v1, verify the hash, and replay the named assumption and theorem. |
| Watanabe / singular learning | v1 PDF/text archived at repository-root-relative `output/pdf/` and hash-replayable; named theorem and equation locators audited | `passed_scoped`; reopen only if the NSR-S claim changes or a closer theorem is identified. |

Network retries on 2026-09-24 to the versioned/public arXiv export endpoints
timed out before any source bytes were obtained.  A timeout is not evidence
for or against a comparator theorem and leaves the rows `source_limited` for
independent local replay.

## Retirement and promotion tests

### Frozen-baseline terminology

Until an actual JMAA receipt is archived, replace “submitted manuscript” in
new status claims by “frozen JMAA-labelled submission package.”  This is a
claim-language correction, not a finding that no external submission occurred.

Promote `submission_unverified` only after archiving a receipt with journal,
manuscript identifier, submission timestamp, exact uploaded-file manifest,
and source commit.  If a receipt identifies different uploaded bytes, retire
the current commit as the “exact submitted source” and register the actual
upload revision instead.

### G1-2 geometric condition

Retire any proposed separation whose “summable envelope” may be chosen after
seeing `G_q`; that unrestricted formulation is vacuous for novelty.  Promote
G1-2 only when one of these outcomes is proved for the exact typed objects:

1. literal F-side `G_q` plus the stated allocation hypotheses constructs the
   same rescaled-normal or cell-integral budget consumed by the physical
   posterior proof; or
2. an explicit model satisfies one side and refutes the other, with all map,
   measure, integrand, indices, and quantifiers fixed.

If the final theorem instead assumes the downstream summable atlas/cell
budget directly, narrow the claim to conditional atlas machinery and retire
the claimed intrinsic-condition advance.

### Comparator and priority claims

For each candidate paper claim, retire or narrow it immediately if a primary
source theorem yields the same conclusion under hypotheses implied by the
candidate hypotheses.  Promotion from `priority_unverified` requires:

1. the exact final claim and all quantifiers frozen;
2. database names, queries, date cutoffs, versions, and citation-chaining
   protocol recorded;
3. primary bytes and theorem locators archived for every positive or close
   result;
4. implication directions audited against the final statement; and
5. an independent human literature review.

Failure to find a theorem under that protocol still supports only a bounded
search report.  It is not a mathematical proof of historical firstness.

### Archived preceding-stage QTDS route

At this historical snapshot the QTDS submission gate was
`blocked_author_actions`.  It would close only
after the author-confirmed metadata/declarations, human analytic read,
supplement decision, clean build archive, final upload manifest, and journal
receipt are present.  If the journal route changes, retire QTDS-specific
format/compliance checks and instantiate the new journal's current rules;
do not reuse this QTDS checklist as evidence for the active second-stage
paper.

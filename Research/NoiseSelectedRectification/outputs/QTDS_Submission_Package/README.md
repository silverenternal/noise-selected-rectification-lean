# QTDS transfer package — Online Resource 1 candidate

当前材料和校验记录见 [QTDS 43 页版交接](QTDS_HANDOFF_20261125.md)。

> **Historical 39-page baseline, not the current manuscript or an upload
> instruction (2026-11-25).** The old `QTDS_Main_Manuscript_Source_Candidate.zip`
> and `QTDS_Review.pdf` below do **not** represent the current review draft and
> must not be used as the current submission. The present 43-page internal
> source and PDF are in [`working-review-draft/`](working-review-draft/), and
> `QTDS_REVISED_WORKING_REVIEW_NOT_FOR_SUBMISSION_20261125.zip` is for internal review
> only. Use the active [QTDS task table](../../manuscript/submission/todo.json)
> and [portal mapping](../../manuscript/submission/QTDS_PORTAL_FILE_MAPPING_DRAFT_20261124.md)
> for current hashes and remaining author confirmations. The Lean supplement
> remains optional.
> Earlier blanket statements below excluding all DCT/integration from Lean are
> superseded by the [scope audit](../../manuscript/QTDS/QT_LEAN_BL_TEST_SCOPE_20261124.md);
> selected DCT and evidence interfaces exist, with the documented limitations.


**Status: technically prepared candidate, not portal-cleared.** Scope is *Preimage Selection and Parabolic Dynamics on a Noncompact Hitting Layer*, not the separate second-stage paper.

## Files for the submission system

Prepare these as **separate portal items** according to the current portal slots; do not upload the historical ZIP bundles.

- `QTDS_Main_Manuscript_Source_Candidate.zip` — `main.tex`, the required rendered `Fig1.pdf`, editable vector source `Fig1.svg`, and `sn-jnl.cls`. The LaTeX source uses the PDF; offer the SVG separately only if the portal requests/accepts editable artwork. Final candidate SHA-256: `a5a7397371887fa6ef2240a2ecca30f72c2a302f0594be7494ddf6aaad0d9c21`.
- `QTDS_Online_Resource_1_Lean_Source_Candidate.zip` — self-contained QTDS-specific source subset: 95 project-local Lean modules, Lake roots for the full included source closure, pinned manifest/toolchain, module map, coverage limits, user-facing README, and scoped trusted-boundary checker. Final candidate SHA-256: `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`.
- `QTDS_Review.pdf` — review rendering of the article, not a substitute for editable source. Current PDF SHA-256: `92e77c424d7aa301b0d217b24fac361840df51e93c956de5e625fc393e14b7aa`.
- `source/title_page.tex` and `source/cover_letter_draft.md` — completion aids, still requiring author confirmation.
- Lean archive reader documentation in `formal-companion/standalone/README.md` and `formal-companion/standalone/COVERAGE_AND_LIMITS.md`.

The article now identifies the Lean companion as **Online Resource 1**. This follows Hugo's instruction to prepare the proof package and supersedes the previous no-supplement staging choice. It does **not** imply that all authors or the Lean-workstream owner have approved the exact archive.

## Page-length check

The official [QTDS submission guidelines](https://link.springer.com/journal/12346/submission-guidelines) specify an abstract of 150–250 words, 4–6 keywords, and other formatting/declaration rules, but state no maximum page count or maximum research-article word count. Eight recent, publicly downloadable QTDS article PDFs ranged from 13 to 103 pages; the median was 31 pages (the 103-page paper is a long outlier). Six of the eight were 41 pages or shorter. The current 39-page A4 single-column review manuscript is therefore long-ish but not exceptional for the journal; do not cut proofs just to hit an invented page cap. Published Springer PDF page counts are only a rough comparator because they are typeset in the journal's smaller trim size.

Sample and page counts are documented in `SUBMISSION_CHECKLIST.md` with DOI links. The sample is a convenience sample of accessible recent PDFs, not a random journal-wide survey.

## Lean companion coverage and limit

The archive's Lean code checks selected identities/geometric and posterior-law interfaces. It does **not** formalize all the manuscript's main analytic or dynamical theorems, especially the global integration/DCT arguments, exact basin, local stability, parabolic path, crossover, and entrance-time results. Its Gaussian normalization, tube/gap conventions, and some constants differ from the article. Do not market it as formal verification of the paper as a whole.

The archive now contains reader-facing metadata, source provenance, build instructions, a module map, and the detailed `COVERAGE_AND_LIMITS.md`. The reader-facing metadata now uses the author list, affiliation, corresponding author, email and ORCID transcribed from the user-provided original submission PDF. All authors should still confirm that these details remain current for this manuscript before upload.

## Remaining submission blockers

- All authors must reconfirm the transcribed author order, affiliation/address, corresponding-author email and ORCID for the current manuscript.
- Every author's approval, originality/no-concurrent-submission, institutional approval and prior-version/reuse disclosures.
- Author contributions, funding and sponsor role, competing interests, data availability, code availability and actual AI-use disclosure.
- The exact Lean archive (`ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`) was replayed on 2026-10-25 from a fresh extraction: `lake build` passed (8,750 jobs), after all nine cached dependencies matched the manifest; the scoped checker passed for 2,369 VPSP declarations using only the documented logical axioms. Logs are `verification/lean_build_replay_20261025.log` and `verification/trusted_boundary_replay_20261025.log`. Lean-workstream-owner sign-off of this exact hash remains pending.
- Independent author review of all article pages, figure/caption legibility, all declarations and references; final portal-slot check.

The estimate and claim-level gap analysis for full-text Lean formalization is in `QTDS_FULL_LEAN_FORMALIZATION_ESTIMATE_2026-10-23.md`; it concludes the full scope is not a two-hour task. See also `SUBMISSION_CHECKLIST.md`, `archive_sha256.txt`, and `lean_replay_status.txt`. Do not upload either historical file whose name contains `DO_NOT_UPLOAD` or `PREVIOUS`.

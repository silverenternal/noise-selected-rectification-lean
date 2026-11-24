# QTDS submission candidate — article plus Online Resource 1

> **Historical 39-page baseline, not the current manuscript or an upload
> instruction (2026-11-25).** The old `QTDS_Main_Manuscript_Source_Candidate.zip`
> and `QTDS_Review.pdf` below do **not** represent the current review draft and
> must not be used as the current submission. The present 46-page internal
> source and PDF are in [`working-review-draft/`](working-review-draft/), and
> `QTDS_WORKING_REVIEW_NOT_FOR_SUBMISSION_20261124.zip` is for internal review
> only. Use the active [QTDS task table](../../manuscript/submission/todo.json)
> and [portal mapping](../../manuscript/submission/QTDS_PORTAL_FILE_MAPPING_DRAFT_20261124.md)
> for current hashes and open gates. Independent human review, author and Lean
> owner sign-off remain outstanding; no candidate here is approved for upload.
> Earlier blanket statements below excluding all DCT/integration from Lean are
> superseded by the [scope audit](../../manuscript/QTDS/QT_LEAN_BL_TEST_SCOPE_20261124.md);
> selected DCT and evidence interfaces exist, with the documented limitations.


**Status: candidate package under author/Lean-owner review; not cleared for portal upload.** This package concerns *Preimage Selection and Parabolic Dynamics on a Noncompact Hitting Layer*, not the separate second-stage periodic-profile paper.

## Page length: published-paper comparison

The official [QTDS author guidelines](https://link.springer.com/journal/12346/submission-guidelines) set no maximum page count or maximum article word count for original research in the current guide. They do specify a 150–250-word abstract, 4–6 keywords, no more than three displayed heading levels, and editable LaTeX/Word sources.

I counted pages from the official Springer-hosted PDFs for eight recent research articles. This is a convenience sample of downloadable papers, not a random or exhaustive issue census; the PDF page count reflects final Springer composition, not the A4 submission layout.

| Published QTDS article | Year | PDF pages | DOI |
| --- | ---: | ---: | --- |
| *Global Centers in Piecewise Linear Equations in the Cylinder* | 2026 | 14 | [10.1007/s12346-025-01425-5](https://doi.org/10.1007/s12346-025-01425-5) |
| *Hausdorff Dimension of the Exceptional Set of Interval Piecewise Affine Contractions* | 2025 | 13 | [10.1007/s12346-025-01246-6](https://doi.org/10.1007/s12346-025-01246-6) |
| *Note on the Metric Entropy for Multivalued Maps* | 2025 | 20 | [10.1007/s12346-025-01245-7](https://doi.org/10.1007/s12346-025-01245-7) |
| *On some aspects of local thermodynamical formalism* | 2026 | 29 | [10.1007/s12346-025-01431-7](https://doi.org/10.1007/s12346-025-01431-7) |
| *Morse Predecomposition of an Invariant Set* | 2025 | 33 | [10.1007/s12346-024-01144-3](https://doi.org/10.1007/s12346-024-01144-3) |
| *Phase Portraits of the Family IV of the Quadratic Polynomial Differential Systems* | 2025 | 34 | [10.1007/s12346-025-01227-9](https://doi.org/10.1007/s12346-025-01227-9) |
| *Nonsmooth Bifurcations in Families of One-Dimensional Piecewise-Linear Quasiperiodically Forced Maps* | 2026 | 41 | [10.1007/s12346-025-01438-0](https://doi.org/10.1007/s12346-025-01438-0) |
| *Invariant Graphs and Dynamics of a Family of Continuous Piecewise Linear Planar Maps* | 2025 | 103 | [10.1007/s12346-025-01221-1](https://doi.org/10.1007/s12346-025-01221-1) |

Sorted median: **31 pages**; range: **13–103**; **6/8** are at most 41 pages. The 39-page A4 review build sits toward the upper end of the ordinary sample, but it is not outside QTDS practice. It is not a reason to cut proofs merely to satisfy a page limit that the official guide does not state. Do not compare the 39 A4 submission pages one-for-one with the smaller trim-size Springer PDFs.

## Candidate files and path

- Current staging choice: **Path A — prepare Lean Online Resource 1**, following the user's instruction that the proof package is required. This supersedes the old Path B staging direction but does not equal coauthor/Lean-owner approval.
- Main-source archive: `QTDS_Main_Manuscript_Source_Candidate.zip` — members `main.tex`, required `Fig1.pdf`, editable `Fig1.svg` artwork source, and `sn-jnl.cls`. The TeX source references `Fig1.pdf`; follow portal instructions for whether to upload the SVG.
- Lean supplement archive: `QTDS_Online_Resource_1_Lean_Source_Candidate.zip` — 95 project-local source modules declared as Lake roots, pinned Lean/Mathlib manifest, README with article metadata transcribed from the original submission PDF, coverage limits, module map, and scoped checker.
- Article review PDF: `QTDS_Review.pdf` — current local review rendering, not a substitute for source.
- Old no-supplement candidate and old mixed review bundle are historical only; both are to be marked `DO_NOT_UPLOAD`.

## Objective article checks

- [x] Main manuscript explicitly cites `Online Resource 1`; the in-text caption describes the item and its claim limits.
- [x] The abstract is within 150–250 words: `detex -w` counts 208 words from the LaTeX abstract source. It contains no citations/undefined abbreviations. Six keywords are present; displayed heading levels are at most three; MSC codes are present.
- [x] References use consecutive square-bracket numbering; DOI links are full `https://doi.org/...` links where available; bibliography contains only cited entries.
- [x] Both displayed tabular summaries are now proper numbered tables with captions and in-text citations: Table 1 (time regimes) and Table 2 (notation). Figure caption remains in the article text, starts with the journal-style “Fig. 1”, and has no closing punctuation per the guideline.
- [x] Main source ZIP contains `main.tex`, required `Fig1.pdf`, editable figure source `Fig1.svg`, and `sn-jnl.cls`; the TeX source requires the PDF but no external bibliography database or other project-local `\\input` dependency.
- [x] Figure file: one-page vector PDF; SHA-256 `50562bbbdfb6c8b86256711853cdd956cbf9698164a0bbd5c80fb4d9a6487de4`.
- [x] The article source was rebuilt from a fresh extraction of the current source ZIP three times; final pass: 39 A4 pages, no unresolved labels/citations, overfull boxes, or LaTeX/package warnings. The review PDF is copied from that exact build; the three-pass output is retained at `verification/article_source_replay_20261025.log`.
- [x] Rendered and sampled pages 1, 3–5 and 38–39 (title/abstract, figure, new numbered tables, declarations, Online Resource caption, references). Remaining pages still need author visual review; this is not a full page-by-page sign-off.

## Full-paper formalization scope

See `QTDS_FULL_LEAN_FORMALIZATION_ESTIMATE_2026-10-23.md` for the claim-level audit and work estimate. Full mathematical formalization is estimated at roughly 190–400 engineer-hours, far beyond the two-hour condition; do not describe Online Resource 1 as full-paper formalization.

## Lean Online Resource checks

- Frozen Lean source: commit `690d2458396f120725b139c5a317c2731fa7aecf`; toolchain `leanprover/lean4:v4.32.1`.
- Eleven selected entry points plus 95-module project-local closure. Intended claims: exact fibre/residual identities; tube geometry and root packing; selected sheet/root mass interfaces; posterior/BL law interfaces.
- Explicit exclusions: full global analytic integration/DCT proof, exact basin, local stability, parabolic orbit/path laws, crossover, and entrance-time laws. Some constants, tube/gap definitions, and prior normalization differ from the manuscript.
- [x] Fresh-extraction `lake build` passed for the exact current archive: all 95 packaged modules were declared as roots and built (8,750 jobs). The local Lake cache was reused only after verifying all nine cached Git revisions match the archive's pinned manifest. Complete replay output is saved at `verification/lean_build_replay_20261025.log`.
- [x] Scoped checker passed on the same exact extraction: 2,369 `VPSP` declarations; allowed logical axioms are `propext`, `Classical.choice`, and `Quot.sound`. Output is saved at `verification/trusted_boundary_replay_20261025.log`.
- [x] Rebuilt/checked the exact current ZIP; every archived file byte-matches its standalone source counterpart, the archive passes integrity testing, and its SHA-256 matches `archive_sha256.txt`.
- [ ] Lean-workstream owner reviews and signs the exact archive SHA-256 `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d` and approves the coverage boundaries. The current archive was independently replayed on 2026-10-25; it is verification for the selected isolated closure, not the full repository or all article claims.
- [x] Reader-facing Online Resource metadata now matches the author list, shared affiliation, corresponding author, email and ORCID shown in the user-provided original submission PDF (`/home/hugo/Documents/@manuscript.pdf`): Yuguo Li, Geng Bo, Jiajun Xu, Jiabin Yu; corresponding author Jiabin Yu; justin@cjlu.edu.cn; ORCID 0009-0009-9074-1665. These details were copied as instructed; final all-author approval of the manuscript and author order remains a separate gate below.
- [ ] Confirm all authors approve use of the exact supplement and wording. Preparation instruction alone is not approval by all coauthors or Lean owner.

## Author-only blockers — do not infer or fabricate

- [x] Author list/order, shared affiliation/address, corresponding author, email and corresponding-author ORCID transcribed from the original submission PDF and applied across the manuscript and Lean reader metadata.
- [ ] Obtain all-author approval of the final manuscript and its author order; this is distinct from copying identity/contact details from the earlier submission.
- [ ] Confirm each author's approval of the exact manuscript and submission, originality, no concurrent submission, institute approval, preprint/prior/related-version and reuse/permissions disclosures.
- [ ] Enter author contributions and competing-interest disclosures in the submission interface as required; provide the corresponding author-confirmed statements in the manuscript/title page. Enter funding information in the interface and state funder/sponsor role in the manuscript where applicable.
- [ ] Supply the required, author-approved Data Availability Statement in the manuscript; confirm whether any datasets were generated/analysed or can be made available. Do not infer “no data” solely from the theoretical subject.
- [ ] Approve the actual AI-use disclosure. The recorded process includes mathematical proof drafting/checking and generative editorial work, which is outside the guide's copy-editing exemption. Name the tool(s), document use in a suitable manuscript location, and state human accountability.
- [ ] Confirm the figure is author-created or permission-cleared.

## Portal and final archive gates

- [ ] Check the live portal's exact file slots. Upload article source, figure, PDF, cover letter/title page, and Online Resource 1 as separately requested; do not assume the portal wants an outer ZIP.
- [ ] Rebuild article and Lean supplement from their exact candidate archives; inspect all output and remove every placeholder.
- [ ] Record final filenames, hashes, source revision, author and Lean-owner approvals, and date. Until every gate passes, call these candidates, not a final submission package.

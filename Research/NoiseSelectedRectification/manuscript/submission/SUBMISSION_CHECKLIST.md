# Submission checklist

> **Historical snapshot, superseded for current routing (2026-11-25).** The
> single-figure source, old archive names and completed checkboxes below do
> not identify or approve the current manuscript. Use the active [QTDS task
> table](todo.json), the current working-review draft under
> `../../outputs/QTDS_Submission_Package/working-review-draft/`, and the
> current author confirmation and portal-mapping records. The current review
> package is not an upload package. No independent review, author approval or
> Lean owner sign-off is implied. Historical evidence below remains intact.


## Inputs that require author confirmation

Fill `AUTHOR_METADATA_AND_DECLARATIONS_FORM.md` before treating any template
or interface field as final.

- [ ] Author order, affiliations, institutional emails, and corresponding author.
- [ ] ORCIDs where the authors choose to provide them.
- [ ] Accurate funding and acknowledgements.
- [ ] Accurate competing-interest declaration for every author.
- [ ] A data-availability statement suitable for this theoretical manuscript
      has been supplied. Do not leave this blank: QTDS says original research
      articles must include one.
- [ ] All authors confirm originality, authorship, and absence of concurrent
      submission.
- [ ] Preprint, prior-version, related-work, and reuse disclosures are accurate.
- [ ] Authors must review and approve an accurate LLM-use disclosure in a
      suitable manuscript location. The v5-v6 workflow included mathematical
      proof drafting and generative editorial content, which the live QTDS
      policy does not classify as exempt copy editing. Do not list an LLM as
      an author or substitute its checks for human accountability.

## Scientific package

- [ ] en/main.tex is the submission manuscript; the Chinese source remains a
      private collaboration companion.
- [ ] Follow `../QTDS/QTDS_UPLOAD_MANIFEST.md` to stage `main.tex` with the
      required `Fig1.pdf` dependency. Confirm the final bundle in
      a clean directory before upload.
- [x] The minimal `en/main.tex` + `figures/Fig1.pdf` layout compiled twice in
      a clean staging directory on 2026-09-26 after the basin-mass,
      finite-entrance, genuinely-nonperiodic-profile, and local-stability-proof
      revisions (25 A4 pages; the second pass had no
      undefined-reference, changed-label, or overfull-box warning). Repeat
      this test on the exact author-approved archive.
- [x] The current parabolic-dynamics revision and three-panel figure compiled
      twice in a fresh minimal staging directory on 2026-09-26 (28 A4 pages;
      no second-pass reference or layout warnings). The source proof and
      figure pages were rendered and visually checked.
- [x] The v5 joint time--noise crossover revision compiled twice from source
      and in a fresh minimal staging directory on 2026-09-26 (30 A4 pages;
      no second-pass reference or layout warnings). The revised vector figure,
      opening page, and new theorem/proof pages were rendered and checked.
      Mathematical dependencies and limits are recorded in
      `../QTDS/QTDS_CROSSOVER_PROOF_AUDIT.md`; this is internal verification.
- [x] The v6 whole-path and direct-supercritical revision compiled twice
      from source and in a clean two-file staging directory on 2026-09-26
      (31 A4 pages; no second-pass reference or layout warnings). The
      first three pages, revised vector figure, and new theorem/proof pages
      were rendered and checked. The odd-step bound was tightened to
      `R(1+epsilon R)` during internal audit. See
      `../QTDS/QTDS_TRAJECTORY_PROOF_AUDIT.md`.
- [x] The v7 supercritical two-parity path and sub-noise entrance
      revision compiled twice from source and in a clean two-file
      staging directory on 2026-09-26 (32 A4 pages; no second-pass
      reference or layout warnings). The first and regime-map pages,
      updated figure, new theorem/proof pages, and references were
      rendered and checked. See
      `../QTDS/QTDS_V7_DYNAMICAL_PROOF_AUDIT.md`; this remains an
      internal check, not independent mathematical review.
- [x] A presentation-only pass moved the complete secondary
      basin-entry and neighbourhood results to Appendix A and removed
      repeated positioning text, preserving the proofs and labels.
      The global-selection, finite-window path, and supercritical
      path theorems now start on pages 9, 11, and 13. The revised
      source and a clean two-file package compiled twice to 31 A4
      pages on 2026-09-26, with no second-pass reference or layout
      warnings. Key pages and appendix transitions were rendered and
      visually checked. Repeat on the final author-approved archive.
- [x] A targeted internal proof and package recheck on 2026-09-27 clarified
      the all-earlier-iterates sub-noise entrance argument and corrected the
      scalar sharpness example's hypothesis boundary. The fresh minimal
      two-file package compiled twice to 31 A4 pages with no second-pass
      citation, reference, or box warnings; all-page contact review plus
      higher-resolution opening, figure, theorem/proof, and reference-page
      checks found no layout defect. PDF metadata and printed keywords agree.
      See `../QTDS/QTDS_V7_DYNAMICAL_PROOF_AUDIT.md`. This is internal
      verification only; repeat on the exact author-approved archive.
- [x] The 2026-09-27 full-manuscript consistency pass checked all formal
      statements, key proof dependencies, introduction/figure/conclusion
      alignment, labels, citation keys, and the 31-page PDF. Explicit
      assumptions, the positive finite-window parameter, and the
      assumed-versus-derived gap wording were corrected. A further metadata
      check corrected the Au--Graham--Thiery page range to 757--782;
      the appendix's excluded uniform-in-time claim now states its
      time-zero obstruction explicitly. See
      `../QTDS/QTDS_FULL_MANUSCRIPT_CONSISTENCY_AUDIT.md`. This remains an
      internal check, not the independent mathematical or author read below.
- [ ] A reader with full-text access has compared the exact theorems of
      Yang--Deng, Rabiee--Ghane--Zaj, and Mohr with the paper's novelty
      claims. Their publicly checked publisher pages are subscription
      previews; metadata/abstract comparison is documented in
      `../QTDS/QTDS_LITERATURE_SCREEN.md` but is not theorem-level review.
- [ ] An independent mathematical reader has checked the sharp parity,
      half-tube, and conditional-law proofs listed in
      `../QTDS/QTDS_PARABOLIC_PROOF_AUDIT.md`, and the new joint-limit and
      first-passage proofs in `../QTDS/QTDS_CROSSOVER_PROOF_AUDIT.md`, plus
      the path and direct diagonal proofs in
      `../QTDS/QTDS_TRAJECTORY_PROOF_AUDIT.md`.
      The v7 supercritical path and sub-noise entrance proofs in
      `../QTDS/QTDS_V7_DYNAMICAL_PROOF_AUDIT.md` are also pending
      independent review.
- [x] The current source follows the no-supplement path: it contains no Lean,
      formal-verification, companion-proof-file, or reproducibility-supplement
      claim, and no Lean-owned material belongs in the upload bundle.  The
      author must still sign the final source-bundle check in
      `../QTDS/QTDS_LEAN_SUPPLEMENT_DECISION.md`.
- [ ] A human analyst has checked the root-cell Gaussian bound, the
      physical-complement decomposition, and the normalization argument.
- [ ] Citation details, theorem numbering, and all mathematical notation have
      been read by an author, rather than only compiled.

## Build archive

- [ ] Compile en/main.tex twice with pdflatex.
- [ ] Archive terminal logs, source commit hash, and the final PDF/source
      bundle actually uploaded to the journal.

## QTDS submission-day journal check

- [x] Reopened the current [QTDS submission guidelines](https://link.springer.com/journal/12346/submission-guidelines)
      on 2026-09-26 and rechecked source-file, abstract, keyword,
      declaration, data-availability, title-page email, and AI-use rules.
      Repeat the check on submission day because the site can change.
- [x] Abstract is within QTDS's stated 150--250-word range (v6 source:
      188 words; v7 source: 203 words by `detex` count, checked
      2026-09-26); recheck after every
      substantive edit.
- [x] The current six keywords meet QTDS's stated 4--6 keyword range.
- [x] The manuscript supplies appropriate MSC codes and uses no more than
      three heading levels.
- [ ] Supply the corresponding author's active institutional email on the
      title page and in the submission interface; do not replace the
      placeholder without author confirmation.
- [ ] Supply author contributions and accurate competing-interest information
      in the submission interface and, where required, in the manuscript.
- [ ] Complete the QTDS AI-use disclosure with author-confirmed wording.
      The live guidelines exempt copy editing only, while the present work
      includes new proof and content drafting. Human authors must take
      accountability for every result and for the final manuscript.
- [ ] Upload all editable LaTeX sources and figure dependencies in the final
      author-approved bundle.  Do not add a supplementary package unless the
      authors deliberately reverse the current no-supplement decision.
- [ ] Use the current submission portal rather than assumptions embedded in
      this repository. The official site can change after this checklist is written.
- [ ] Transfer the author-confirmed title-page fields into the journal's
      required location (separate title page or manuscript).

title_page_template.tex and cover_letter_template.md are templates only.
They deliberately contain no fabricated authorship, funding, or declaration.

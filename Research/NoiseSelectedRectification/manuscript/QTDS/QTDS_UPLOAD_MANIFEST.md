# QTDS upload manifest

> **Historical snapshot, superseded for current routing (2026-11-25).** The
> single-figure source, old archive names and completed checkboxes below do
> not identify or approve the current manuscript. Use the active [QTDS task
> table](../submission/todo.json), the current working-review draft under
> `../../outputs/QTDS_Submission_Package/working-review-draft/`, and the
> current author confirmation and portal-mapping records. The current review
> package is not an upload package. No independent review, author approval or
> Lean owner sign-off is implied. Historical evidence below remains intact.


**Status:** staging guide, not an assertion that the listed materials have
been author-approved for upload.

## Main manuscript source bundle

- `../en/main.tex`
- `../figures/Fig1.pdf` (required by `main.tex`)
- `../figures/Fig1.svg` (editable vector source for the figure; submit if the
  portal permits or asks for the original artwork)
- the LaTeX class/package environment required by `main.tex`

Compile the source twice in a clean staging directory before upload.  The
figure PDF is the required rendered dependency. The SVG is its editable vector
source; retain it with the submission archive and provide it when requested by
the submission system. The generator script is a local build aid, not a
manuscript dependency.
The archived Markdown rendering and revision-planning documents in this
directory are history only and
must not be included in the upload archive.

**Staging evidence (2026-09-25):** after the local-basin, finite-entrance, and genuinely
nonperiodic-profile revisions, a directory containing only the two items above, in the
displayed `en/` and `figures/` layout, compiled twice with `pdflatex` to the
25-page manuscript with no undefined citation/reference, changed-label, or
overfull-box warning on the second pass.  Repeat this check on the exact final
author-approved archive.

**Figure-file evidence (2026-09-24):** `Fig1.pdf` is a one-page
vector PDF with embedded fonts and no raster image stream.  It is therefore
not subject to a bitmap-resolution shortfall; retain the PDF rather than
substituting a screenshot or compressed raster export.

**Current v4 staging evidence (2026-09-26):** after the sharp parabolic
and selected-law parity theorems and the three-panel figure revision,
the minimal `en/main.tex` plus `figures/Fig1.pdf` layout compiled
twice to 28 pages.  The second pass reported no unresolved reference,
citation, changed-label, overfull-box, or underfull-box warning.
The revised figure remains a one-page vector PDF with embedded fonts.
This is a technical check, not author approval of the final upload.

**Current v5 staging evidence (2026-09-26):** after the first-stage-derived
joint normal-coordinate law, uniform parabolic crossover, selected-law
time--noise limit, shrinking-target entrance-time theorem, and updated
three-panel vector figure, the same minimal two-file layout compiled twice
to 30 A4 pages. The second pass had no unresolved reference, citation,
changed-label, overfull-box, or underfull-box warning. The opening page,
new theorem/proof pages, and figure were rendered and visually checked.
`QTDS_CROSSOVER_PROOF_AUDIT.md` records the internal mathematical audit;
independent human review and author approval are still pending.

**Current v6 staging evidence (2026-09-26):** after the whole-path
parabolic-flow and direct supercritical diagonal theorems, proof-bound
repair, literature comparison, and updated analytical figure, the
two-file `en/main.tex` plus `figures/Fig1.pdf` layout compiled twice
to 31 A4 pages. The second pass had no unresolved reference,
citation, changed-label, overfull-box, or underfull-box warning.
The first three pages, figure, and new theorem/proof pages were
rendered and visually inspected; the figure is vector with embedded
fonts. Internal proof dependencies are in
`QTDS_TRAJECTORY_PROOF_AUDIT.md`. This is not a substitute for an
independent human mathematical review or author-approved upload bundle.

**Current v7 staging evidence (2026-09-26):** after the supercritical
two-parity path and sub-noise entrance theorems, shortened analytical
positioning, regime table, and updated vector figure, the same two-file
layout compiled twice from source and in a clean minimal staging folder
to 32 A4 pages. The second pass had no reference, citation, or box
warnings. The first and third pages, figure, new theorem/proof pages,
and references were rendered and visually inspected. Internal proof
dependencies are in `QTDS_V7_DYNAMICAL_PROOF_AUDIT.md`; independent
human review and author approval remain pending.

**Presentation-only structure pass (2026-09-26):** the complete older
finite-entrance and neighbourhood estimates were moved, with their
proofs and labels preserved, to Appendix A; the scalar sharpness
calibration is now Appendix B. The global-selection, finite-window
path, and supercritical path theorems start on pages 9, 11, and 13.
The source and the minimal two-file staging package each compiled
twice to 31 A4 pages with no second-pass reference or box warnings.
The opening, figure, moved-section boundary, principal theorem, and
reference pages were rendered and visually inspected. Repeat the
check on the exact author-approved upload archive.

**Targeted internal recheck (2026-09-27):** after the explicit all-earlier-
iterates entrance comparison, the scalar sharpness wording correction, and
PDF keyword synchronization, the same two-file package compiled twice in a
fresh clean staging directory to 31 A4 pages. The second pass had no
reference, citation, overfull-box, or underfull-box warning. The 31-page
contact sheet and higher-resolution opening, figure, theorem/proof, and
reference pages were visually checked. The figure PDF contains embedded
fonts and no raster image streams. This remains staging evidence, not an
author-approved upload archive.

**Full-manuscript consistency pass (2026-09-27):** the explicit-assumption,
parameter-domain, notation, and related-work corrections listed in
`QTDS_FULL_MANUSCRIPT_CONSISTENCY_AUDIT.md` were compiled in the same clean
two-file layout. The PDF remains 31 A4 pages, with no second-pass reference,
citation, or box warnings; all pages were screened and the opening, figure,
and references were checked at higher resolution. The article-full-text,
independent-reader, author-declaration, and final-archive gates remain open.

## Metadata and submission fields

- `../submission/title_page_template.tex` is a fill-in template, not a final
  title page.  The authors must provide the corresponding author, active
  institutional email, affiliations, declarations, and other bracketed
  fields.
- `../submission/cover_letter_template.md` requires author confirmation of
  originality, approval, and any disclosure before it is used.
- `../submission/AUTHOR_METADATA_AND_DECLARATIONS_FORM.md` consolidates the
  author-confirmed facts required to finalize the templates and interface
  fields; it is a private completion aid, not an upload file.
- The final title-page/manuscript package must contain an author-confirmed
  `Statements and Declarations` section, including the required competing-
  interests declaration and the applicable data-availability statement.  The
  template contains placeholders only; a submission with placeholders is not
  ready for upload.

## Supplementary material: current staging path (2026-10-23)

The current staging path is **Path A — prepare Lean Online Resource 1**, following the user's explicit instruction that the proof companion is required. The manuscript now cites `Online Resource 1` and includes a concise caption. Current candidates under `outputs/QTDS_Submission_Package/` are `QTDS_Main_Manuscript_Source_Candidate.zip` (SHA-256 `a5a7397371887fa6ef2240a2ecca30f72c2a302f0594be7494ddf6aaad0d9c21`) and `QTDS_Online_Resource_1_Lean_Source_Candidate.zip` (SHA-256 `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`). The manuscript citation, caption, filenames, module map, README, and archive checksums must stay synchronized.

This is preparation status, not author/Lean-owner approval. The supplement must not be represented as checking the full article: it covers selected exact fibre/residual identities, geometry, Gaussian root-packing, and posterior-law interfaces. It does not formalize the article's global dominated-convergence/integration arguments or its basin, local-stability, parabolic orbit/path, crossover, and entrance-time results. Some constants, tube definitions, and Gaussian normalization conventions differ. The precise limits are recorded inside the archive.

The exact Lean candidate archive (SHA-256 `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`) was replayed from a fresh extraction on 2026-10-25: `lake build` passed (8,750 jobs) and the scoped trusted-boundary checker passed (2,369 declarations; allowed axioms `propext`, `Classical.choice`, `Quot.sound`). All nine cached dependency revisions matched the pinned manifest. Logs are retained in `outputs/QTDS_Submission_Package/verification/`.

Before upload: have all four authors confirm that the author order, affiliation, Jiabin Yu's corresponding-author role, email and ORCID transcribed from the original submission PDF remain correct for this manuscript; obtain author and Lean-workstream-owner approval of the exact hash and claim boundaries; confirm the final `Online Resource 1` citation/caption and resolve all remaining declaration placeholders; upload the PDF/main source/figure and ZIP in the separate portal slots the portal requests; archive the final approved files and SHA-256 values. The formerly recorded Path B decision is preserved as history in `QTDS_LEAN_SUPPLEMENT_DECISION.md` and is superseded as the current staging instruction.

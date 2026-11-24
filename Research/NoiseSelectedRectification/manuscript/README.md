# Global preimage selection for noncompact fibres — manuscript workspace

## Current QTDS review route (2026-11-25)

The user has directed that all project files may serve the QTDS submission.
The active task table is [`submission/todo.json`](submission/todo.json).
The current internal review source and PDF are in
[`../outputs/QTDS_Submission_Package/working-review-draft/`](../outputs/QTDS_Submission_Package/working-review-draft/);
the corresponding review ZIP is explicitly `NOT_FOR_SUBMISSION`. These are
not author-approved or independently reviewed submission files. The
[author confirmation list](submission/QTDS_AUTHOR_MUST_CONFIRM_20261124.md)
and [portal mapping draft](submission/QTDS_PORTAL_FILE_MAPPING_DRAFT_20261124.md)
record the remaining gates. The old single-figure `en/main.tex`, Chinese
mirror and 39-page candidate are earlier snapshots, not the current draft.

## Historical manuscript notes

The following describes the earlier paired manuscript snapshot, retained for
provenance; its old routing and build instructions do not identify the current
review package. This directory contains paired historical manuscripts:

- `en/main.tex`: the earlier English QTDS-facing source.
- `zh/main_full.tex`: a complete Chinese reading mirror of that earlier English
  QTDS manuscript, built as `zh/main_full.pdf`.
- `zh/main.tex`: an older, incomplete Chinese draft retained for provenance.

The full Chinese mirror follows the English theorem and proof structure for
`F_g(x,y)=(y g(x),y(y-1))`; its prose is machine-assisted and that English source was authoritative for
the earlier snapshot. P1 and P2 close the profile-uniform geometry and
normalized posterior-law proof, and P3 closes the aligned sharpness and
theorem-level prior-art boundary.  The source is technically complete for
review; remaining author-side submission steps are listed in
`P4_SUBMISSION_READINESS.md`; the proof and formal claim map is in
`REPRODUCIBILITY.md`.

Historical build commands for that earlier snapshot (not the current review bundle):

```bash
python3 -m pip install 'matplotlib>=3.7'
python3 figures/build_fibre_selection_figure.py --language en
python3 figures/build_fibre_selection_figure.py --language zh

cd Research/NoiseSelectedRectification/manuscript/en
pdflatex -interaction=nonstopmode -halt-on-error main.tex

cd ../zh
python3 build_full_translation.py
xelatex -interaction=nonstopmode -halt-on-error main_full.tex
xelatex -interaction=nonstopmode -halt-on-error main_full.tex
```

The Chinese figure uses Noto Sans CJK SC; install the system Noto CJK font
package before building the Chinese companion.  The figure script emits PDF
and SVG assets under `figures/`; the current selected PDF/SVG assets are
versioned and can be rebuilt from the script.

Do not submit either source before completing the author metadata, current
journal-format check, and independent analytic read required by the P4 gate.

The ready-to-fill author-facing submission materials are in submission/:

- title_page_template.tex
- cover_letter_template.md
- SUBMISSION_CHECKLIST.md

The earlier QTDS submission boundary is recorded in
`QTDS/QTDS_SUBMISSION_SCOPE.md`; its former restrictions on using later
project work are superseded by the current user-directed scope. Exact Lean
coverage and owner approval remain separate requirements.

For the QTDS-facing editorial and upload review, use
`QTDS/QTDS_JOURNAL_FIT_AND_COMPLIANCE_AUDIT.md` and
`QTDS/QTDS_UPLOAD_MANIFEST.md`. Historical JMAA materials remain in their
original locations for provenance; they are not the current submission route.

Before an upload that includes or omits the formal supplement, complete the
two-path consistency sign-off in `QTDS/QTDS_LEAN_SUPPLEMENT_DECISION.md` with
the authors and the separate Lean workstream owner.

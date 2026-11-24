# Global preimage selection for noncompact fibres — manuscript workspace

This directory contains paired working manuscripts for the same pure-analysis
result:

- `en/main.tex`: the English QTDS-facing source.
- `zh/main_full.tex`: a complete Chinese reading mirror of the current English
  QTDS manuscript, built as `zh/main_full.pdf`.
- `zh/main.tex`: an older, incomplete Chinese draft retained for provenance.

The full Chinese mirror follows the English theorem and proof structure for
`F_g(x,y)=(y g(x),y(y-1))`; its prose is machine-assisted and the English
source remains authoritative. P1 and P2 close the profile-uniform geometry and
normalized posterior-law proof, and P3 closes the aligned sharpness and
theorem-level prior-art boundary.  The source is technically complete for
review; remaining author-side submission steps are listed in
`P4_SUBMISSION_READINESS.md`; the proof and formal claim map is in
`REPRODUCIBILITY.md`.

Build locally:

```bash
python3 -m pip install 'matplotlib>=3.7'
python3 figures/build_fibre_selection_figure.py --language en
python3 figures/build_fibre_selection_figure.py --language zh

cd docs/formal_architecture_lean4/Research/NoiseSelectedRectification/manuscript/en
pdflatex -interaction=nonstopmode -halt-on-error main.tex

cd ../zh
python3 build_full_translation.py
xelatex -interaction=nonstopmode -halt-on-error main_full.tex
xelatex -interaction=nonstopmode -halt-on-error main_full.tex
```

The Chinese figure uses Noto Sans CJK SC; install the system Noto CJK font
package before building the Chinese companion.  The figure script emits PDF
and SVG assets under `figures/`; generated PDF/SVG files are intentionally not
versioned because they are rebuilt from the script.

Do not submit either source before completing the author metadata, current
journal-format check, and independent analytic read required by the P4 gate.

The ready-to-fill author-facing submission materials are in submission/:

- title_page_template.tex
- cover_letter_template.md
- SUBMISSION_CHECKLIST.md

The QTDS submission boundary and file ownership are recorded in
`QTDS/QTDS_SUBMISSION_SCOPE.md`.  In particular, QTDS positioning changes do
not authorize changes to later mathematical results or the separately managed
Lean workstream.

For the QTDS-facing editorial and upload review, use
`QTDS/QTDS_JOURNAL_FIT_AND_COMPLIANCE_AUDIT.md` and
`QTDS/QTDS_UPLOAD_MANIFEST.md`. Historical JMAA materials remain in their
original locations for provenance; they are not the current submission route.

Before an upload that includes or omits the formal supplement, complete the
two-path consistency sign-off in `QTDS/QTDS_LEAN_SUPPLEMENT_DECISION.md` with
the authors and the separate Lean workstream owner.

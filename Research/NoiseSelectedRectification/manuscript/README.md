# Gaussian posterior selection on noncompact fibres — manuscript workspace

This directory contains paired working manuscripts for the same pure-analysis
result:

- `en/main.tex`: the English JMAA-facing source.
- `zh/main.tex`: a Chinese companion for proof review and collaboration.

They are deliberately synchronized around the same proved theorem for
`F_g(x,y)=(y g(x),y(y-1))`.  P1 and P2 close the profile-uniform geometry and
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
xelatex -interaction=nonstopmode -halt-on-error main.tex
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

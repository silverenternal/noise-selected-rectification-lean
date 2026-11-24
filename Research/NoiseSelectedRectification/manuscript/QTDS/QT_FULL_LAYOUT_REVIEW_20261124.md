# Full visual layout review of the 45-page working PDF

Date: 2026-11-24. This is an internal layout review, not independent mathematical review or author approval. It applies only to `working-review-draft/QTDS_Working_Review_20261124.pdf`, SHA-256 `22c7438b794410bf09d8a1902bd211b359e647796112d414e86688583a3d9a56`; any subsequent revision requires a fresh review of the affected pages.

## Method and results

- Confirmed 45 A4 pages by `pdfinfo`; rendered **every** page with `pdftoppm -r 85 -png` and visually inspected pages 1–45 in four-page contact sheets at the original raster resolution. Re-rendered pages 4 and 43 at 150 dpi to inspect the figures and captions more closely. This resolution limits the extent to which tiny glyph defects and print legibility can be assessed.
- No obvious clipping or overlapping of body text, equations, tables, figures, captions, page numbers, or references was observed at this resolution. This is not a glyph-by-glyph or mathematical correctness check.
- The rendered page-number sequence is 1–45, with no empty pages; `pdftotext -layout` extracts all 45 numbers in order and finds neither literal `??` nor the Unicode replacement character. `pdffonts` lists 47 font records, all reporting embedded fonts. These checks do not establish citation correctness or complete font/glyph fidelity.
- Figure 1 and Table 1 appear together on page 4; the figure's smallest annotations are legible at the 150 dpi rendering but small relative to body text. Figure 2 and its caption fit on page 38. The probability display added to Corollary 7 fits on page 33. The final bibliography fits on pages 44–45.

## Items remaining for final layout

1. **Whitespace and float placement:** page 42 ends after the sentence referring to Figure 3 and has substantial unused space. Figure 3 is alone, vertically centred with its caption, on page 43 and leaves substantial white space. This is readable but can be improved after content and author facts are frozen; modifying float placement requires rechecking the affected pages and declarations.
2. **Small graphics text:** parts of Figure 1 and especially the Figure 3 legend are small at the present included size. They are discernible in the 150 dpi render, but should be verified at the journal's actual print/display size before final production; zooming in a raster preview alone is not a print-size readability test.
3. **Review-only text:** page 44 contains author-confirmation placeholders in the declaration section. Appendix C (page 37) and Appendix D (page 38) retain `working` in their headings. These are expected in the internal review version and require disposition before final submission. The title-page corresponding email also remains provisional pending author confirmation.
4. The statement of the scalar-delay proposition spans pages 37–38, interrupted by the Figure 2 float at the start of page 38. Its continuation is identifiable and neither formula nor caption is clipped, but final float placement may be reviewed for reading continuity.

Source has not been edited as part of this inspection. This record does not turn the working PDF into a final submission candidate, verify source/data claims, or replace external and author sign-off.

## Subsequent float placement correction

After this full review, the Figure 2 block and its introductory paragraph were
moved from before Proposition 13 to after its proof, with no change to their
mathematical text. A temporary three-pass build still has 45 pages: the full
proposition statement now appears together on page 37, its proof continues
on page 38, and Figure 2 follows the proof on page 38. Page 38 was rendered
at 100 dpi and checked; no clipping or overlap was observed. The original
full 45-page inspection above applies to its stated previous PDF hash. The
revised document requires its own recorded build hash and any other affected
page checks before final handoff.

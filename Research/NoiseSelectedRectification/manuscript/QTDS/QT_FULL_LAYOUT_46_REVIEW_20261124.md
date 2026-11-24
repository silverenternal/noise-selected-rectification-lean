# QTDS 46-page working PDF: visual layout review

2026-11-24. Inspected `outputs/QTDS_Submission_Package/working-review-draft/QTDS_Working_Review_20261124.pdf`, SHA-256 `6bebb9fffbec71dc9f3065e6c9b3643c3a355b595db42b1a98aa90656912c828`, not any earlier or later PDF. This is a layout review, not a proof review, author sign-off, final-print check or authorization to submit.

## Method

`pdfinfo` reports 46 A4 pages. `pdftoppm -r 85 -png` rendered every page into `/tmp/qtds-layout-46/`; all 46 were visually inspected in twelve sequential 2×2 contact sheets. Pages 4, 39, 44 and 45 were also rendered and inspected individually at 150 dpi, focusing on the three revised figures, captions and declarations. Inspection at these raster resolutions does not establish every glyph, mathematical expression or final production-scale legibility.

`pdftotext -layout` split into 46 nonempty pages; the last nonblank extracted line on each matched page numbers 1–46 in order. There were no literal `??` sequences or Unicode replacement characters. `pdffonts` listed 47 font entries, all with `emb=yes`. This confirms neither the semantic correctness of all cross-references nor journal production acceptance.

## Findings

1. **Important float interruption on pages 3–5.** The introduction's sentence ends page 3 at “tends”; a full page 4 then holds Fig. 1 and its caption, and page 5 begins with two tables before the sentence resumes “to 1/2 in probability.” This visually interrupts a single sentence across a float page and table block. Reposition the float(s) or adjust the sentence/page break and check the resulting complete PDF again. This is a readability issue, not a claim that the limit is incorrect.
2. **Minor display continuation at pages 12–13.** Theorem 3's displayed conclusions cross the page boundary: page 13 begins with a standalone “and” before the next display. The expressions remain readable but could be kept together or rephrased in a later typesetting pass. Likewise the aligned estimate at pages 24–25 continues with `:= C…` at the top of page 25; retaining the two lines together would improve readability if it can be done without disrupting surrounding material.
3. **Revised figures.** Fig. 1 and Fig. 3 are each on a separate float page (pages 4 and 44); page 43 has substantial whitespace before Fig. 3. Fig. 2 and its caption occur on page 39, with Appendix D beginning below. No apparent clipping or overlap was seen in figures, captions, plotted curves, axis labels or tick marks at the inspected resolutions. Fig. 3's new upper/lower description agrees with its panel arrangement. The enlarged label treatment is visibly more legible; final printed-size and accessibility checks remain necessary, including mathematical subscripts and pale contours.
4. **Author statements remain open.** Page 45 visibly contains author-confirmation placeholders for contribution, funding, conflicts, data and AI use. The affiliation, author list and contact on page 1 also require the previously recorded author confirmation; their appearance is not proof that the facts are approved. Appendices C and D retain “working” labels on pages 37 and 39, appropriate only to this internal review draft.
5. No obvious body-text, displayed-formula, table, figure-caption or reference-list clipping/overlap was observed in the rendered pages. All 46 pages contain content, and page 46 contains bibliography entries rather than a single isolated trailing word. A full-page visual pass at this resolution is not a guarantee of journal acceptance, correct mathematics, accessibility at every output device, or final page-by-page inspection after further edits.

## Subsequent pagination adjustment

After the full review above, the introductory dynamics paragraph was kept
together using the standard `needspace` LaTeX package. A fresh temporary
three-pass build remains 46 pages: the paragraph now appears together on page
5 instead of being interrupted after “tends”; the global-selection theorem's
previously isolated “and” also appears with its displayed formula on page 13.
Pages 3, 5 and 13 were rendered at 90 dpi and visually checked. The full
46-page inspection above remains specific to its stated earlier PDF hash;
new source/PDF and package hashes are recorded separately in the build log.
The aligned-estimate continuation and final-print checks remain to assess.

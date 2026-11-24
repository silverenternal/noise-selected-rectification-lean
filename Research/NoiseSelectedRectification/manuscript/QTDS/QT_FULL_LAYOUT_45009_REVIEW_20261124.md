# Current 46-page QTDS working PDF: full visual layout review

2026-11-24. Reviewed the working PDF SHA-256
`45009dddf1b393898f253008ebe4784064a3c7d4e25695387eef89b41c467d51`.
This is a technical visual check only, not an independent human mathematical
review, author sign-off, print-production approval, or authorization to
submit.

## Method

`pdfinfo` reports 46 A4 pages. `pdftoppm -r 85 -png` rendered all pages; all
46 were visually examined in twelve sequential four-page contact sheets.
Pages 4, 39, 44, 45 and 46 were additionally rendered and inspected at
150 dpi for the three figures, captions, pending declarations and references.
These raster inspections cannot guarantee every mathematical glyph or final
publisher-scale legibility.

`pdftotext -layout` yielded 46 nonempty pages with final nonblank footer lines
numbered 1–46, no literal `??`, and no Unicode replacement characters. All
47 entries in `pdffonts` had `emb=yes`. These mechanical checks do not
establish citation accuracy, semantic correctness or mathematical validity.

## Findings

- The prior introduction sentence interrupted by a full figure page and two
  tables is now contained in one paragraph on page 5; no sentence is split
  across the intervening figure and tables. The tables appear before their
  first textual explanation on page 5, a float placement that is readable
  but can be revisited at final typesetting. The former isolated “and” before
  the second global-selection display is now on page 13 with its equation.
- Fig. 1, its caption and the three vertically arranged panels occupy page 4;
  Fig. 2 and its caption appear on page 39; Fig. 3 and its upper/lower caption
  occupy page 44. No apparent clipping or overlap of figures, plot labels,
  tables, body text, displayed equations or bibliography was observed at the
  inspected resolutions. Fig. 1 and Fig. 3 use separate float pages, and
  page 43 has substantial whitespace. The grey contour strokes and smaller
  mathematical subscripts still require final production-size and
  accessibility/contrast checks.
- The proposition spanning pages 38–39 and several proofs crossing page
  boundaries remain legible in their ordinary reading order. Page 46 contains
  a substantial bibliography rather than a single isolated trailing line.
- The metadata on page 1 and the author declarations on page 45 remain
  unconfirmed; the latter explicitly contain placeholders. Appendices C and
  D remain labelled as working material. These are intentionally open review
  issues, not approved submission text.

The current manuscript, PDF and all other project materials were left
unchanged. Later edits require checks against the new PDF hash; this report
is not a final-page audit for a future version.

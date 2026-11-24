# QTDS working figures: printed-size readability revision

2026-11-24. This is a technical preflight, not author approval or mathematical
proof review. The journal's [artwork guidance](https://link.springer.com/journal/12346/submission-guidelines)
says figure lettering is usually about 8–12 pt at final size; actual publisher
production dimensions and the final authorized manuscript still need checking.

The manuscript class reports `\textwidth=372.0pt` in TeX points, equivalent
to approximately 370.61 PDF points. The earlier original widths of Fig. 1,
Fig. 2 and Fig. 3 were respectively 507.6, 370.8 and 604.8 PDF points; the
manuscript renders each at its text width. Thus an earlier nominal 7 pt Fig. 1
label appeared at about 5.1 pt, and an 8 pt Fig. 3 legend at about 4.9 pt.
Fig. 2's 8 pt notes were approximately 8.0 pt.

- Fig. 1 uses the same formulas, contours, evidence-order guides and three
  flow curves in a vertical three-panel arrangement. Its candidate canvas is
  370.8 PDF points wide, so main labels/ticks specified at 8.5 pt appear about
  8.5 pt in this manuscript. Curve initial values are in panel (c)'s title;
  the illustrative-constant qualification remains in the caption. The figure
  environment now allows a float page so the larger artwork stays near its
  first citation.
- Fig. 2 retains the same scalar layers, sign encoding and shading. Its former
  8 pt notes use 8.5 pt; its CSV is unchanged.
- Fig. 3 keeps both limiting-probability curves and their signed difference,
  with vertically arranged panels. Labels are specified at 10 pt, ticks at
  9 pt and the canvas is 370.8 PDF points wide. Its caption and generator
  README now say upper/lower rather than left/right. Numerical CSV values are
  unchanged. Mathematical subscripts may be smaller than the quoted base font.

A fresh three-pass LaTeX trial with all three revised figures produced 46 pages,
with no LaTeX warning, overfull box or undefined reference. At 90 dpi, pages
4, 39, 44 and 45 were visually checked: the three figures, captions and
pending declarations show no apparent clipping or overlap. Figures 1 and 3
are on their own float pages; the one-page increase over the earlier 45-page
review draft is a readability tradeoff. These checks do not verify the full
manuscript page-by-page at the new hash and do not approve the figure claims.
The extraction, regenerated data and raster comparisons are recorded in the
technical build log for the corresponding review package.

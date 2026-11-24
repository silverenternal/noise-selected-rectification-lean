# Scalar capture-layer diagram — internal review asset

This figure illustrates the **scalar** map `p(y)=y(y-1)` and the
classification in `Research/NoiseSelectedRectification/outputs/QTDS_Submission_Package/working-review-draft/scalar-capture-review.tex` (from the repository root), or `../../review/scalar-capture-review.tex` (from the extracted review ZIP's `figure-source/capture-diagram/` directory). It is not an independent proof, an approved figure, or a complete planar first-hitting classification.

Run from this directory:

```sh
python3 capture_layers.py
```

The script produces `capture_layers.pdf` (vector figure),
`capture_layers.svg` (editable vector figure), `capture_layers.png` (preview)
and `capture_layers.csv` (recursive points and first scalar hit indices).
It requires Python, Matplotlib and its numerical dependencies. It checks the
recursive identities, finite first-hit times for `j=0,…,6`, and midpoint
signs in the five displayed open intervals. These floating-point checks are
diagnostics; the exact argument is in the manuscript proposition.

## Exact graphical meaning

- The horizontal coordinate is the scalar initial base coordinate `y_0`;
  the open circles at `-1` and `2` are the **excluded boundary points** of
  the scalar basin `(-1,2)`. They are not finite-capture points.
- The filled circles are the depicted points of the capture set, and `k`
  is the first index such that `p^k(y_0)=0`. In particular `k=0` at `0`
  and `k=1` at `1=r_0`; `1-r_0=0` is the sole duplicate.
- Colored lines and plus/minus signs describe the limit sign of the **even**
  iterates on the open intervals between these points. The filled endpoints
  are excluded from the sign assertion because they hit zero in finite time.
  Each sign is encoded by text as well as color.
- The dotted gray segments near `-1` and `2` stand for further capture
  points and alternating open intervals; they are not uniform-sign regions
  or exact depictions of the infinite set. The figure labels only
  `r_0,r_1,r_2` and their reflections, while the CSV includes through `r_6`.
- The shaded `T_0` and `T_1` are only the projections onto the scalar
  coordinate of the strips `|y|<δ` and `|y-1|<δ`, with the illustrative
  choice `δ=0.18` satisfying `0<δ<1/2`. Neither shading includes a
  tangential restriction: it is **not** an isolated-root box, a two-dimensional
  posterior region, or a probability contour. The strip endpoints are open.
- A first scalar hit at time `k` guarantees the planar map hits `(0,0)` at
  time `k+1`; it hits at `k` only when the fibre coordinate is zero at that
  instant. This diagram does **not** assert that the planar hitting time is
  always `k`.

For a manuscript caption, the corresponding conservative wording is:

> Scalar finite-capture points and eventual even-iterate signs for
> `p(y)=y(y-1)`. Filled points have the indicated first scalar hitting time
> `k` of zero; signs refer to open intervals. Further alternating layers
> accumulating at the excluded basin endpoints `−1` and `2` are omitted.
> Shading shows the scalar projections of the strips `|y|<δ` and
> `|y−1|<δ` for `δ=0.18`, with no tangential restriction.
> The planar hitting time can be `k` or `k+1` depending on the fibre coordinate.

The picture should be inspected at final printed size; its symbols duplicate
the sign color for grayscale accessibility. No claim about an exact
publication-status, editorial approval, or numerical proof is made.

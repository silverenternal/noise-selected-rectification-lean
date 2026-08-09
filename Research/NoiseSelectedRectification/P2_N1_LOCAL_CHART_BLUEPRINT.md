# N1 local-chart blueprint: actual residual coordinates before global assembly

## Statement to formalize

At every point of a literal NSR-S stratum satisfying the N0 `C^2`
compatibility predicate, and for a named linear ambientization of the
rank-selected product coordinate, construct a positive-radius ball on which:

1. the actual rank-selected coordinate is defined;
2. its square ambient derivative has a strictly positive determinant lower
   bound; and
3. its zero-residual slice is equivalent to the original `F=z_0` fibre,
   not merely the derivative-range projected fibre.

The radius is the minimum of the IFT/determinant radius and the original
fibre-recognition radius.  This is a genuinely shared local geometric window.

## Inputs and non-inputs

`C^2(F)` and local projected-fibre compatibility are the only F-side inputs.
The linear ambientization is an explicitly named coordinate identification
needed by the square finite-dimensional COV theorem; it is not a normal frame,
an atlas, a tail estimate, or a posterior datum.  Its role must remain visible
until a frame-free Hausdorff COV theorem is formalized.

## Analytic use and failure mode

The determinant lower bound gives a local inverse-chart regularity window;
the N0 Gram theorem identifies its normal block with the true derivative.
`P2NSRSLocalCOVCell.lean` additionally records a named measurable source,
named image, local injectivity, genuine within-cell derivative, square-COV
identity, and arbitrary determinant oscillation tolerance.  It does **not**
yet identify a whole-cell inverse determinant with `tangentDensity/J_alpha`,
nor provide a measurable normal-frame field.  A proof that stops here cannot
invoke `P2InverseResidualChartCoV` as though the coarea density were already
derived.  The exact remaining N1 contract is recorded in
`P2_N1_NORMAL_COAREA_GAP.md`.

## Base inverse-normal calibration

On the same chart, the inverse of the actual rank-selected derivative sends
the genuine normal block `(DF|N)n` back to `n`.  Together with the N0 Gram
identity, this is the exact base-point reciprocal-`J` orientation check.  It
is not a whole-cell determinant formula; confusing the two would be the
same error as replacing a nonlinear Jacobian by its value at one point.

# Periodic canonical matching-scale localization and tail consumer (2026-09-27)

**State: passed for the concrete periodic canonical allocation, conditional on
`HasCanonicalNearLevelNonescape`.**

The pair
`N2PeriodicCanonicalBallProjection20260927.lean` and
`N2PeriodicCanonicalBallTailConsumer20260927.lean` now closes the geometric
tail route for the literal original periodic selected cells.

The projection module proves:

- sheet-centred reciprocal-grid balls are stable under vertical projection;
- least-index disjointification transfers projected points to the same or an
  earlier owner trace;
- the periodic residual controls sheet distance by `2 * ‖F‖`;
- every actual isolated source has radius at most `1/2`, using the COV
  injectivity certificate to exclude radius-one balls;
- points in isolated half-balls are within `3 * ‖F‖` of their root centre;
- every low-residual point in the original selected tail lies in a
  matching-scale owner-incidence thickening or in the literal off-sheet set.

The tail consumer combines that inclusion with the already proved mixed-owner
incidence charge and Gaussian shell estimate.  It proves an arbitrarily small
normalized selected-tail likelihood coefficient for the sheet branch and then
for the full original selected tail, with the off-sheet contribution handled
by the independent `o(ε)` estimate.

The result retains the actual canonical nonescape premise.  The remaining
periodic gate is solely an F-side proof of that premise for the fixed
`Classical.choose` source family; this evidence does not identify a replacement
atlas or remove that premise.

Verification: focused Lean compilation of both modules passes; all reported
declarations use only `propext`, `Classical.choice`, and `Quot.sound`.


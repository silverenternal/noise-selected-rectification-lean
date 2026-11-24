# R4 left-root neighbourhood lower-bound blueprint

Date: 2026-09-24

For `0 < m`, `L ≥ 2`, define the left-root radius `r = L^(-n/m)` and window
`Icc (-r) r`.  The module proves `r > 0`, so this is a positive-measure
closed interval.  Since the exponent is nonpositive, `r ≤ 1`; hence a point
in the window satisfies `|y| ≤ r` and `|y-L| ≤ 3L/2`.

The scale identity `r^(2m) = L^(-2n)` combines with the remote estimate to
give `y^(2m) (y-L)^(2n) ≤ (3/2)^(2n)`, and exponentiation yields
`exp (-(3/2)^(2n)/2) ≤ h m n L y` on the left-root window.

This is only a pointwise floor and positive-window-measure producer.  It does
not integrate the floor, state a root-neighbourhood integral lower bound, use
the right root, combine root windows, or assemble display (13).

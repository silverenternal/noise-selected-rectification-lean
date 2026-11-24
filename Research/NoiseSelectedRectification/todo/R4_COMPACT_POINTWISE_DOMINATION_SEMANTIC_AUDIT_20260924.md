# R4 compact pointwise domination semantic audit

Date: 2026-09-24

`R4CompactPointwiseDomination20260924.lean` exports exactly three inequalities
for `|y|^alpha * h m n L y`:

* `abs_rpow_mul_h_le_three_rpow_on_compact` gives `<= 3^alpha` on
  `Set.Icc (-1) 3`, under `alpha >= 0` and `0 <= L <= 2`.
* `abs_rpow_mul_h_le_left_compact_tail` gives
  `<= |y|^alpha * exp (-y^(2*(m+n))/2)` for `y < -1`, under `0 <= L`.
* `abs_rpow_mul_h_le_right_compact_tail` gives
  `<= |y|^alpha * exp (-y^(2*(m+n))/(2*3^(2*n)))` for `3 < y`, under
  `L <= 2`.

The left and right statements intentionally omit assumptions which their
pointwise algebra does not use, including `alpha >= 0` and positive contact
orders.  They do not supply an integrable whole-line envelope: no union of
regions, measurable set split, integral, `H`, quotient, or normalized object
is defined or inferred.

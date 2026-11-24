# G4 positive-scale endpoint atom (2026-09-12)

## Scope

This blueprint isolates the finite-dimensional algebraic endpoint step used
after a commuting Gaussian flow has already supplied coordinatewise positive
scales and equality of their squared variances.  The atom proves that a
positive scalar scale is determined by its square, and packages the result
coordinatewise for an arbitrary index type.

## Formal targets

From `BrenierStationarity.lean`:

* `positive_scale_eq_of_sq_eq`;
* `commutingGaussian_scales_unique`.

## Deliberate boundary

This is an endpoint identification atom only.  It assumes positivity and
coordinatewise square equality.  It does not prove a closed OU
difference-quotient operator, dissipation estimate, convergence of a
nonlinear flow, or Brenier selection in the NSR-S setting.  In particular,
the hypotheses are not supplied by this atom itself.

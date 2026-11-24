# R4 fixed weighted-profile full-line moment blueprint

Date: 2026-09-24

The required producer is finite full-line mass for each fixed weighted
profile, retaining the active contact order on its own branch:

* the left profile assumes `m > 0`, with `n : Nat` unrestricted;
* the right profile assumes `n > 0`, with `m : Nat` unrestricted;
* both require `α ≥ 0`.

The construction combines the existing positive-ray integrability theorem
with the already checked reflected/compact closed-halfline middleware.  The
two complementary carriers are then reassembled into `volume`.

For either profile and every real endpoint `a`, nonnegativity and
`Measure.restrict_le_self` give its `Iic a` and `Ici a` integral bounded by
the same unevaluated full-line integral.

The stopping boundary is exact: this supplies fixed-profile finite mass and
restriction monotonicity only.  It does not evaluate either integral, combine
physical branches, prove a change-of-variables statement, compare a
normalizer, or establish a normalized law.

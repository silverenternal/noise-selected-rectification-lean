# N1 affine log-mismatch nonconstancy blueprint (2026-09-24)

## Literal objects

Fix an actual `AffineAlignedFirstNormalTubeCell P`.  Its physical cell is the
pullback of the open square of radius `P.squareRadius`, centred at the global
coordinate of the anchored centre `q = affineAnchoredStratumCenter P.R.A 0`.
The radius is strictly positive by `P.window.criterion.square_radius_pos`.

The function under audit is exactly
`affineAlignedPhysicalLogMismatch P epsilon`; no live density, explicit raw
weight, selected chart, centre, or cell is replaced.

## Atomic calculation

Write the anchored centre as `(c,0)` in `planeToPair` coordinates.  On the
literal zero fibre, at `pairToPlane (s,0)`, the residual is zero and the
fixed-centre explicit product coordinate is `(0,s-c)`.  Hence

`logMismatch(s) = -s^2/2 + 2*(s-c)^2`.

For any `h > 0`, the centre and the two tangent points `c+h` and `c-h` obey

`(L(c+h)-L(c)) + (L(c-h)-L(c)) = 3*h^2 > 0`.

Therefore at least one tangent point has mismatch different from the centre.
Taking `h = P.squareRadius / 2` keeps all three points inside the exact open
square defining `P.cell`.

## Target Lean statements

1. Exact on-zero-fibre polynomial formula.
2. Membership of centre and both half-radius tangent perturbations in `P.cell`.
3. Existential two-point nonconstancy in the same actual cell.
4. Via the registered injectivity bridge, nonconstancy of the real live
   correction on the same actual cell for every compatible prior.

## Semantic boundary

This proves nonconstancy of the explicit correction/mismatch on the actual
aligned physical cell.  It does not identify the explicit translated-raw law
with the live selected inverse-COV law; instead it proves that identification
cannot be achieved by one cellwise scalar correction on this cell.

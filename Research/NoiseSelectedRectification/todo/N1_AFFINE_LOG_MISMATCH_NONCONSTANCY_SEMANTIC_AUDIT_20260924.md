# N1 affine log-mismatch nonconstancy semantic audit (2026-09-24)

## Audited identity

The proof uses the same objects throughout:

- physical cell: `P.cell` from the input
  `AffineAlignedFirstNormalTubeCell P`;
- centre: `affineAnchoredStratumCenter P.R.A 0`, which is definitionally the
  centre used to define `P.cell`;
- explicit chart: `affineExplicitProductChart` at that same centre;
- mismatch: `affineAlignedPhysicalLogMismatch P epsilon`;
- correction: `affineAlignedPhysicalRealCorrection P prior epsilon`.

No canonical child, pair-owned cell, enlarged square, alternate chart, or
almost-everywhere representative is substituted.

## Witness audit

Let `c` be the first `planeToPair` coordinate of the anchored centre and let
`h = P.squareRadius / 2`.  The proof uses

- `pairToPlane (c, 0)`;
- `pairToPlane (c + h, 0)`;
- `pairToPlane (c - h, 0)`.

The centre belongs to the open square because its radius is positive.  Both
perturbed points remain in the same square because `0 < h < squareRadius`.
All three are on the literal zero fibre.

## Formula audit

At `pairToPlane (s,0)` the exact affine residual is zero and the exact
fixed-centre product coordinate is `(0,s-c)`.  Lean proves

`logMismatch(s) = -s^2/2 + 2*(s-c)^2`.

The sum of the two changes from the centre equals `3*h^2`, which is positive.
Thus at least one perturbation differs from the centre.  This argument is
valid for every real `epsilon`, including zero, because the residual numerator
is exactly zero and Lean's totalized division evaluates the zero term to zero.

## Claim boundary

The result refutes cellwise constancy of the registered log mismatch and of
its positive real correction.  It therefore rules out a single scalar
proportionality between the aligned physical numerator and the explicit
translated-raw weight on this actual cell.

It does not identify either weight with the live selected inverse-COV density,
does not assert a posterior theorem, and does not establish any publication or
priority claim.

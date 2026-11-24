# Affine C1 compact-sandwich final composition semantic audit (2026-09-24)

## Construction count

The final theorem invokes
`AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_compactSandwich` exactly
once.  The resulting `Q'` and the `S : AffineC1CoordinateCompactSandwich Q'`
are retained through the rest of the proof.  It does not invoke
`exists_halfRadius_finite_determinantBound` or any other refinement theorem.

## Literal determinant object

The bounded function is the determinant in
`affineAlignedLiveInverseDeterminant Q'.P`, evaluated at

`(affineAlignedSelectedDerivativeEquiv Q'.P).symm (WithLp.toLp 2 p)`.

The proof unfolds this only by definitional `change` to the derivative of the
same strict local inverse composed with the same derivative equivalence.  No
raw inverse, global affine inverse, or replacement density occurs.

## Literal compact set

The determinant compact set is `e.symm '' S.K`, where `e` is the same
derivative equivalence belonging to `Q'`.  Compactness is inherited directly
from `S.isCompact_K`.  C1 control comes directly from
`S.K_subset_inverseBall` and `Q'.inverse_agreement_c1`.

The cylinder point enters `S.K` through the exact canonical coordinate-subcell
bridge and `S.chartImage_subset_K`.  Thus the bound is proved on the exact
normal/base product used by the direct consumer.

## Analytic inputs

- physical integrability uses `Q'.P.cell`;
- coordinate integrability uses `S.K`, the selected chart of `Q'`, the local
  inverse of `Q'`, and the derivative equivalence of `Q'`;
- coordinate-cell measurability uses that exact coordinate preimage;
- global product measurability uses the exact live inverse-COV density of
  `Q'.P`;
- the direct determinant consumer receives the same `Q'`, `H`, prior and
  epsilon.

## Returned geometry

The theorem returns the literal equalities and inclusion supplied by the one
construction:

- `Q'.P.R = Q.P.R`;
- `Q'.P.squareRadius = Q.P.squareRadius / 2`;
- `Q'.P.cell subset Q.P.cell`.

Both `H` and the explicit normal constant `N` are proved different from
infinity.


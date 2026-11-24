# N1 affine live scalar-normalizer middleware semantic audit (2026-09-24)

## Identity ledger

All physical terms use the same `P.cell`, anchored centre
`affineAnchoredStratumCenter P.R.A 0`, ambient `volume`, compatible `prior`,
and `epsilon`.  The selected term uses exactly
`affineAlignedSelectedProductCell P`, its stored selected derivative
equivalence, and the matching product Lebesgue measure.

## Proven scope

The explicit weight is pointwise positive and finite.  Consequently the
quotient

```text
aligned physical numerator / explicit translated raw weight
```

is an exact correction: multiplying it back by the explicit weight recovers
the aligned numerator pointwise and under the same-cell lintegral.  Constancy
of that correction is equivalent to constant proportionality on the cell.
Under a supplied same-cell inverse-COV equality, the identical constant is
transported to the live selected product mass.  If the constant is nonzero
and finite, it cancels from the two cell-normalized physical densities.

## Boundary

No theorem proves the correction constant.  The result therefore does not
identify the unnormalized translated-raw and live selected masses, does not
identify the explicit global inverse with the selected local inverse, and
does not call either cell-normalized expression the full posterior.  The
normalization theorem concerns only the literal cell masses displayed in its
statement.

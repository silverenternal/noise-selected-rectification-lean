# N1 affine C1 live positive-mass composition semantic audit (2026-09-24)

## Exact physical object

The support argument is applied to
`affineAlignedPhysicalWeight P prior epsilon` on `P.cell` with ambient
`volume`.  The real-valued function used for measurability is definitionally
connected to that exact ENNReal weight by
`affineAlignedPhysicalWeight_eq_ofReal_realWeight`; it is not a proxy density.

The nonempty point is exactly
`P.R.A.allocation.anchored.center 0`, and `center_mem_cell` places it in the
same open affine coordinate square `P.cell`.

## Exact measure transfer

`affineCorrectedExplicitCellMeasure_eq_alignedPhysical` identifies the exact
corrected measure with the restricted physical numerator measure.  The live
positivity step uses only `hsubset.total_mass`, whose two sides are exactly
the corrected and live measures occurring in the normalized transport.

## Quantifiers and boundary

Physical and corrected mass positivity hold for every real `epsilon`; the
same-witness existential consumer retains `epsilon > 0` because that is the
premise of the previously proved half-radius COV composition.  No finiteness,
probability-instance, parent-cell conclusion, or global assembly is claimed.

Verification status: root focused replay passed for all five endpoints with
standard axioms only; registration/full replay remains pending.

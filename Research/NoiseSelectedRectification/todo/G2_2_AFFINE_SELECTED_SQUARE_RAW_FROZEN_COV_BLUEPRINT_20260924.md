# G2-2 selected square raw/frozen COV blueprint

## Exact question

For an explicit global-coordinate square, does the registered global affine
coordinate equivalence identify frozen-seed product mass with ambient raw
pullback mass, and can the already proved selected-source square be used only
to locate one such square inside the actual selected source?

## Atomic interface

`G2_2AffineSelectedSquareRawFrozenCOV20260924` consumes the Borel-coordinate
square and the measure-preserving global inverse from the preceding global
coordinate modules.  It proves equality of the two masses on that square and
its ambient pullback.

## Failure gate

The result must not be treated as a canonical selected-cell COV: no theorem in
this module supplies an owned cell, a live inverse-COV density equality, a
canonical `sliceCharge` transport, a tail estimate, or a uniform radius.
Any consumer requiring one of those objects remains blocked until it receives
that exact object.

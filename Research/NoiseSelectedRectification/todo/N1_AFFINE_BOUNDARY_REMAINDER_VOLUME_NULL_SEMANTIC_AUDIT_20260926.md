# N1 affine canonical boundary volume-null semantic audit (2026-09-26)

The proof retains the literal `affineSheetNSRSSkeleton.zeroFibre`, the literal
`affineSheetGlobalProductCoordinateInv`, and the actual ambient `volume`.
The coordinate preimage is computed as `{0} ×ˢ univ`; the ordering follows the
project's `(normal,tangent)` global coordinate, so no swapped surrogate fibre
is introduced.

The boundary remainder is not replaced by a closure or an abstract boundary:
its definition is used directly, and the final subset proof extracts its
second intersection component.  Thus the result applies to every literal
canonical child boundary remainder with no extra regularity assumption.

The result is suitable for a caller whose source measure is absolutely
continuous with respect to ambient volume.  It does not by itself prove the
same nullity for arbitrary measures, nor does it supply pair-specific
measurability or selected inverse-COV on the relative-interior core.

# N1 affine selected-subset COV producer semantic audit (2026-09-24)

The producer changes only the cell argument of the existing generic theorem,
from `P.cell` to its literal selected preimage subcell `B_S`.  It retains the
same centre, Euclidean selected chart, local inverse, agreement window,
derivative equivalence, physical density, live inverse-COV density, frozen
Haar product density, and product reference measure.

The output product set is rewritten only with the proved exact identity
`canonicalOwnedCoordinateSubcell B_S = selectedCell ∩ S`.

The theorem is still conditional on the parent inverse-window, integrability,
coordinate-cell measurability, and live-density measurability premises.  It
does not claim these premises from a bare `AffineAlignedFirstNormalTubeCell`.

Root focused Lean replay passed for the sole endpoint with only `propext`,
`Classical.choice`, and `Quot.sound`.  Registration and full replay remain
pending.

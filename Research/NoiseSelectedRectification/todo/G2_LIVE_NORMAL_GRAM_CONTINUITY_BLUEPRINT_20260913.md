# G2 live normal-Gram continuity under kernel stability

## Goal

Record the strongest continuity statement available from the existing fixed-domain
Gram theorem: if the derivative kernel at every point of a set equals the kernel
at a selected base point, then the live intrinsic normal Gram factor agrees with
the continuous fixed-domain factor and is continuous on that set.

## Boundary

This conditional interface does not prove kernel stability for an arbitrary
`NSRSFibreSkeleton`; absent that hypothesis the live normal space can rotate or
change rank, so the general continuity obligation remains open.

## Verification

The companion Lean file is checked with `lake env lean`; axioms are audited with
`#print axioms`.

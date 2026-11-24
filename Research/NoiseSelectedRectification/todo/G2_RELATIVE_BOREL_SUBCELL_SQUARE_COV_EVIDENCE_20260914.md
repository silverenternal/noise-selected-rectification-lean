# G2 relative Borel subcell square-COV atom

Status: `passed` for the ambient square change-of-variables restriction;
`in_progress` for the relative Hausdorff/coarea bridge.

## Verified result

`P2NSRSCanonicalBorelSubcellCOV.lean` proves two statements from one
`IsCanonicalOwnedCOVCell` certificate.  Let `cell` be any Borel subset of its
literal source ball.  Then:

1. the actual nonlinear image `localCOVCellChart '' cell` is Borel; and
2. for every real integrand `g`,

```text
integral_(chart '' cell) g
 = integral_cell |det(actual chart derivative)| * (g o chart).
```

The theorem is parameterized by the certificate radius.  It therefore applies
to the least reciprocal-grid certificate that owns a
`nearLevelCanonicalAllocatedCell`, rather than only to an independently
shrunk local neighbourhood.  The already verified allocation inclusion
`nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex` supplies the
source-subset premise at that eventual instantiation.

## Validation

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalBorelSubcellCOV.lean
```

passed on 2026-09-14.  The two declarations report only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` or custom axiom occurs.

## Exact boundary

This is an ambient, dimension-preserving square COV identity.  It does not
create a normal/tangent product preimage for an arbitrary allocated Borel
cell, disintegrate it over normal fibres, or identify the zero-normal trace
with that allocation's literal Hausdorff slice charge.  Consequently it does
not prove the G2-2 premise

```text
epsilon^(-rank) * physicalMass(allocatedCell, epsilon)
  <= C * allocatedSliceCharge.
```

The remaining relative-coarea theorem must establish that same-cell
normal-fibre disintegration and the actual Jacobian/prior comparison.  This
refines, but does not discharge, the blocker recorded in
`G2_SAME_CELL_CANONICAL_COAREA_BLOCKER_20260914.md`.

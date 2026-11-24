# G2-2 affine base-footprint same-child incidence semantic audit (2026-09-24)

## Literal object check

- The footprint on both sides uses `affineSheetNSRSSkeleton`, the same clean
  witness, the exact anchored centre `A.allocation.anchored.center i`, and the
  same ambient `cell`.
- The image map is the exact `actualZeroSlice` occurring in
  `affineJointCell` at anchored centre `i`.
- The target is the literal `affineCanonicalChild hnonescape hne k`; the
  canonical index is not changed or existentially selected.
- The cross-cell is the literal intersection for the same `A`, `i`, and `k`.

## Claim boundary

The theorem is an equivalence of set-incidence predicates.  It supplies no
new nonescape witness, no selector, no injectivity, no Jacobian calibration,
no measure transport, no area comparison, and no `sliceCharge` estimate.
In particular, the two right-hand obligations remain open producers; the
single-child obstruction prevents deriving the child-image condition from a
disjoint covering alone.

## Disposition

`passed` if the focused Lean check succeeds and both declarations report only
the standard project axiom boundary.  Global registration is intentionally
left to the root integrator.

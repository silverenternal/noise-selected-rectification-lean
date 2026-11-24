# G2/N2 geometric blocker replay audit (2026-09-13)

## Scope

This replay checks whether the retired fixed physical pointwise Gaussian
majorant can be promoted to the general NSR-S cell-integral budget required by
G2-2/N2.  It is an evidence audit, not a theorem claim.

## Replayed evidence

`P2GaussianPhysicalEnvelopeObstruction.lean` builds the three obstruction
lemmas for a quadratic Gaussian peak on a fixed physical cell.  The focused
kernel check succeeds and its trusted boundary contains only `propext`,
`Classical.choice`, and `Quot.sound`.  Thus a finite integrable pointwise
majorant on that fixed physical cell cannot be used as a generic prerequisite.

The surviving route is a rescaled normal envelope or a cell-integral budget.
`todo/N2_INDEXED_BUDGET_INTERFACE_AUDIT_20260913.md` verifies the abstract
measurability, disjointness, and finite head/tail interfaces, but it does not
provide the physical-cell owner map, normal-coordinate Jacobian, residual
energy lower bound, or a uniform comparison with intrinsic `G_q` mass.

## Gate result

`G2-2` remains `in_progress`; the fixed physical pointwise route is `retired`.
No general NSR-S physical tail or Gaussian cell-budget theorem is promoted by
this audit.

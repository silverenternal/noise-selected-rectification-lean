# N2 affine transport scan (2026-09-26)

## Scope

This audit is restricted to the active second-stage N2 interfaces.  QTDS,
JMAA, and the preceding N1 affine construction are not counted as second-stage
completion.

## Checked positive route

The affine calibration in
`N1AffineWeightedPhysicalIntrinsicReassembly20260924.lean` proves, for the
literal pair-indexed affine cells, an exact physical square-COV identity,
followed by a tangent Gaussian envelope and one-time intrinsic reassembly.
`N2PromotedAffineCellImageIdentification20260926.lean` additionally identifies
the promoted affine cell with an inverse image of a normal-window rectangle.
These results require affine-specific cells, the explicit `hweight` envelope,
and the `hfloor` lower bound.  They do not provide a caller for the generic
near-level disjointified allocation.

## Remaining interface obstruction

The generic N2 allocation exposes only measurable disjointified source cells
and source inclusion.  It does not provide inverse-chart image equality (nor
Hausdorff/coarea transport).  The finite countermodel in
`N2DisjointificationImageObstruction20260926.lean` shows that source
disjointification and image disjointification do not commute for a noninjective
map.  Therefore the affine COV route cannot be promoted to a generic physical
`Spec` or owner-budget theorem without an additional image-identification
hypothesis.

## Decision

No unconditional N2 transport theorem was added in this scan.  The existing
conditional middleware remains the correct boundary:

* `N2OwnerBudgetCOVCellBound20260926.lean` consumes an explicit COV identity
  and source-side majorant domination;
* `N2NSRSPhysicalSpecFromGqBudget20260926.lean` consumes normalized physical
  domination and owner budget, deriving the per-cell bound;
* physical COV/image transport and allocation-specific domination remain
  blocked.

This file records a negative result rather than promoting an affine-scoped
calibration as generic N2 completion.

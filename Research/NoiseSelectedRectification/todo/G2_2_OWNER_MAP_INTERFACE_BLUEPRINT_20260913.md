# G2-2 physical allocation owner-map interface blueprint (2026-09-13)

## Target

Relate each indexed physical allocation cell to the literal intrinsic stratum
mass used by `HasClosedGridIntrinsicGqBudget`.  The intended consumer needs an
owner map `owner : ℕ → ι` and a uniform cell estimate charged to
`closedGridIntrinsicGqStratumMass ... (owner n)` (or a summable child budget
whose total is bounded by that mass).

## Existing interface

`P2NSRSNearLevelFrozenGramInterface.lean` already defines
`nearLevelCanonicalAllocationIndex` and its projection
`nearLevelCanonicalAllocationLabel : ℕ → ι`.  The label is obtained from the
same `chosenCanonicalSourceIndex` used to build the allocation, so it is a
literal owner candidate rather than a newly selected atlas.  Existing lemmas
also expose the corresponding base point and derivative ambientization.

## Proof obligations not discharged

The repository has no theorem proving that the Gaussian integral over cell `n`
is bounded by the intrinsic mass of `owner n`, nor a finite multiplicity/child
budget estimate when several cells share one owner.  Measurability and pairwise
disjointness of cells only permit summing such estimates after they are proved.
The finite-head refinement similarly gives an exact decomposition but no
geometry-to-`G_q` bound.  Adding the owner map as an assumption would merely
restate the missing theorem.

## Decision

Promote the existing label as a documented interface candidate; keep G2-2
`in_progress` until the cell-to-stratum Gaussian/area estimate and multiplicity
control are kernel-checked.  If those hypotheses cannot be derived from the
NSR-S assumptions, record the route as `blocked` rather than asserting a
general owner theorem.

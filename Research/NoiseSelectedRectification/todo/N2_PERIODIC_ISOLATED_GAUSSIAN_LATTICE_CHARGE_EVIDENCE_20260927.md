# Periodic canonical isolated-owner Gaussian lattice charge

Status: verified local increment, 2026-09-27.

`N2PeriodicIsolatedGaussianLatticeCharge20260927.lean` proves:

- `gaussianPDFReal_le_isolatedBudget_of_mem_ball`: pointwise density ceiling near each real integer isolated root, using the existing summable `periodicIsolatedGaussianBudget`.
- `gaussianReal_isolated_ball_le_budget`: measure of each radius-`r` tangent ball is bounded by its length times that budget.
- `gaussianReal_integer_grid_ballUnion_le`: the full integer-grid tangent ball union has Gaussian mass `O(r)` for `0<r≤1/4`.
- `gaussianReal_isolated_normalBall_le`: the normal-height-one ball has Gaussian mass `O(r)`.
- `periodic_actualIsolatedOwner_incidence_rankTwo`: the actual periodic Gaussian prior charges the isolated-owner incidence union of the original canonical selected cells by an explicit finite constant times `r²`, for every selected head `N`.

The geometric input `N2PeriodicIsolatedCanonicalGridGeometry20260927.lean` proves the owner trace lies on the integer grid and that `periodicSelectedRawSource` disjointifies to exactly the original canonical selected cells. Explicit atlas boxes never replace these cells.

Focused verification: from repository root, run
`lake env lean Research/NoiseSelectedRectification/N2PeriodicIsolatedGaussianLatticeCharge20260927.lean`.
All five `#print axioms` outputs list only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. The module is registered in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.

Boundary: the rank-two isolated prior charge has a fixed finite coefficient. The complete mixed owner-incidence `o_N(r)` rank-one charge still requires combining it with the sheet owner-incidence charge at a head-dependent small radius; low-residual localization of the full canonical allocation remains a separate retraction obligation. No unconditional NSR-S claim follows here.

Follow-on same-allocation composition: `N2PeriodicCanonicalMixedOwnerCharge20260927.lean` proves `periodicMixedChartOwnerTrace_eq_fullOwnerTrace`, so the sheet/isolated union is exactly the full boundary-owner zero trace in the physical chart. Its `exists_initial_periodic_mixedOwner_incidence_small_rankOne` combines the selected sheet incidence `o_N(r)` with the isolated `O(r²)` charge and yields, for every positive coefficient, a head `N` and cutoff `δ>0` such that the literal full-owner incidence preimage has prior mass ≤ coefficient × `r` whenever `0<r<δ`. This is an actual physical union on the original disjointified canonical selected sources. Focused Lean and `#print axioms` pass with no `sorryAx`. Matching-scale low-residual localization remains explicit and separate.

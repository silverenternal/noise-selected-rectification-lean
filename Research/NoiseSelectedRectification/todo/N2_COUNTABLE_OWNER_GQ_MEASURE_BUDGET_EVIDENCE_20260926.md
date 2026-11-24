# N2 countable owner `G_q` measure budget evidence (2026-09-26)

## Lean source

`Research/NoiseSelectedRectification/N2CountableOwnerGqMeasureBudget20260926.lean`

## Certified result

`tsum_le_owner_budget_of_fiberwise_bound` aggregates any countable family of
nonnegative slice masses from a per-owner fibre bound into the global owner
`tsum`. It uses `ENNReal.tsum_fiberwise`; repeated labels are allowed and no
injectivity or finite-fibre hypothesis is inferred. The existing NSR theorem
`tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_tsum` in
`N2DisjointOwnerFiberGqMeasureBridge20260926` instantiates the fibre bound and
charges the full labelled physical zero-slice `G_q` series to the intrinsic
owner budget under the explicit common-dimensionality certificate; this file
keeps the generic aggregation lemma as reusable glue.

## Boundary

This closes the countable aggregation after a genuine disjoint-cell weighted
measure budget. It does not supply the unresolved disjointification-to-COV
image identity, normal-to-physical `Spec`, off-fibre likelihood transport, or
the small-noise posterior assembly. The common Hausdorff dimension remains an
explicit premise.

## Verification

The source is registered in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.
Run `lake build`, `lake env lean scripts/NSRTrustedBoundary.lean`, and
`python scripts/NSRAuditCoverage.py` after registration.

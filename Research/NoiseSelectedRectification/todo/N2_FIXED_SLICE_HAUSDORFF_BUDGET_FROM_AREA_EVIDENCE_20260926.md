# N2 fixed-slice Hausdorff budget from area certificates

Implemented `N2FixedSliceHausdorffBudgetFromArea20260926.lean`.

The theorem `tsum_areaIntegral_fiber_le_owner_region` proves a fibrewise
Hausdorff budget for repeated owner labels.  Every slice supplies an explicit
`ExternalInjectiveAreaCertificate`; pairwise disjoint image and owner
containment are caller premises.  The proof rewrites each image Hausdorff
measure by the certified area formula and applies the disjoint-owner measure
budget.  No coarea, Jacobian comparison, or source-to-physical injectivity is
inferred.  This is therefore a conditional fixed-slice middleware and keeps
the genuine transport boundary explicit.

Validation: `lake env lean Research/NoiseSelectedRectification/N2FixedSliceHausdorffBudgetFromArea20260926.lean` passes.

Finite-head bridge (2026-09-26):
`finset_sum_areaIntegral_le_owner_tsum` lifts the same certified fibre budget
through `ENNReal.sum_le_tsum` and `ENNReal.tsum_fiberwise`, so every finite
physical head of certified slices is bounded by the total owner-region
Hausdorff mass. Repeated labels are allowed. This is a finite-head consumer,
not a proof of the missing physical certificates.

Validation: `lake env lean Research/NoiseSelectedRectification/N2FixedSliceHausdorffBudgetFromArea20260926.lean` passes.

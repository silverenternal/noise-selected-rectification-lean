# N2 near-level labelled zero-slice physical-base evidence (2026-09-26)

## Verified Lean artifact

`N2NearLevelCanonicalStratumSlicePhysicalBase20260926.lean`

The theorem
`canonicalOwnedPhysicalBase_nearLevelCanonicalAllocatedStratumSlice_eq_self`
proves that the physical-base operator
`cell ∩ {z | forward z = target}` is definitionally reduced, on the promoted
labelled slice, to that slice itself.  The proof uses the existing
`forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell`
certificate; no injectivity or unproved area formula is assumed.

The theorem
`integralOn_nearLevelCanonicalAllocatedStratumSlice_chart_image_eq_integralOn_actualDerivative`
feeds this exact zero-fibre slice into the checked square-COV source theorem.
It gives the chart-image integral / determinant integral identity for the
labelled slice, inheriting measurable source inclusion from the ambient
allocation cell.

## Boundary

This is a zero-fibre identification and ambient square-COV identity.  It does
not identify the chart image with a Hausdorff slice image, nor provide the
normal-coordinate Jacobian/coarea transport or a common `G_q` majorant.  Those
remain explicit N2/N3 external analytic interfaces.

## Verification

`lake env lean Research/NoiseSelectedRectification/N2NearLevelCanonicalStratumSlicePhysicalBase20260926.lean`
passes.  The artifact is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.

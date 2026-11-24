# N1 affine intrinsic-measure finiteness from budget — evidence (2026-09-24)

**Status:** passed locally; conditional on the exact global intrinsic budget.

`N1AffineIntrinsicMeasureFinitenessFromBudget20260924.lean` proves
`intrinsicMeasure_zeroFibre_lt_top_of_affine_closedGridBudget`.

| Check | Evidence | Result |
| --- | --- | --- |
| Same skeleton/dimension/measure | The theorem type retains all arguments literally | passed |
| Budget-to-total-mass identity | `P2NSRSCanonicalSliceCharge.intrinsicMeasure_univ` | passed predecessor |
| Zero-fibre restriction | `measure_mono (subset_univ _)` | passed |
| No unproved affine integrability | `hbudget` remains an explicit premise | passed boundary |

Focused elaboration completed with only the standard trusted axioms
`propext`, `Classical.choice`, and `Quot.sound`.  Registration replay is
recorded after the shared root build and trusted-boundary checks complete.

Full registered-tree replay passed after registration: `lake build
Research.NoiseSelectedRectification.N1AffineIntrinsicMeasureFinitenessFromBudget20260924`
completed 8,881 jobs; `lake env lean scripts/NSRTrustedBoundary.lean` checked
14,636 VPSP declarations; `scripts/check_nsr_trusted_boundary.sh` passed; and
coverage was 546 cited / 1,186 closure / 0 missing / 0 uncovered.  Snapshot:
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_n1_affine_intrinsic_budget.json`,
SHA-256 `5433458fcb0dd73d9fc753c6e8474997797c2f0db22224cfae83804ed66f263d`.
`git diff --check` passed.

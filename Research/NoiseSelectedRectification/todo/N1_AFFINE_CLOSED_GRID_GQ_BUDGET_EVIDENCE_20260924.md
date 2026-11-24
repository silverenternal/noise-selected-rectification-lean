# Evidence: affine literal closed-grid `G_q` budget

Source: `N1AffineClosedGridGqBudget20260924.lean`.

Checked declarations:

- `one_eighth_le_affineSheet_closedGridDerivedUsableRadius`;
- `affineSheet_closedGridIntrinsicGq_le_gaussianEnvelope`;
- `affineSheet_closedGridIntrinsicGqStratumMass_ne_top`;
- `affineSheet_hasClosedGridIntrinsicGqBudget`.

Focused command: `lake env lean Research/NoiseSelectedRectification/N1AffineClosedGridGqBudget20260924.lean`. It passed with only `propext`, `Classical.choice`, and `Quot.sound` reported for the listed declarations. Registered build passed: 8,885 jobs. Full replay passed: `NSRTrustedBoundary.lean` checked 14,688 `VPSP` declarations; `check_nsr_trusted_boundary.sh` found no `sorry`, custom axiom, or `opaque`; coverage was 549 cited / 1,195 closure / 0 missing / 0 uncovered; and `git diff --check` passed. Snapshot: `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_n1_affine_gq_budget.json`.

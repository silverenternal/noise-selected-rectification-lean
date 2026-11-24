# N1 affine exact closed-grid Taylor selector — evidence (2026-09-24)

**Status:** passed and registered.

`N1AffineClosedGridTaylorExact20260924.lean` proves the global affine
zero-Taylor-error identity, the actual index-zero closed-ball certificate,
and exact values of the canonical index/window/remainder.

| Check | Evidence | Result |
| --- | --- | --- |
| Literal derivative | `fderiv_affineSheetPlaneForward` | passed |
| Exact residual cancellation | continuous-linear `map_sub` plus `abel` | passed |
| Canonical, not chosen, selector | `canonicalClosedTaylorCertificateIndex_le_of_certificate` | passed |
| Kernel boundary | module `#print axioms` | only `propext`, `Classical.choice`, `Quot.sound` |
| Focused build | `lake build Research.NoiseSelectedRectification.N1AffineClosedGridTaylorExact20260924` | passed |

The full registered-tree replay is to be recorded only after the shared root
registration is replayed.

Registered-tree replay passed: `lake build
Research.NoiseSelectedRectification.N1AffineClosedGridTaylorExact20260924`
completed 8,882 jobs; the trusted-boundary checker inspected 14,645 VPSP
declarations; `scripts/check_nsr_trusted_boundary.sh` and `git diff --check`
passed. Coverage was 547 cited Lean sources / 1,190 local closure sources /
0 missing / 0 uncovered. Snapshot:
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_n1_affine_closed_grid_taylor_exact.json`,
SHA-256 `435cfdb3d3d91773dc6aa2a408440099b96d340f34e25611a816aed58b92ad82`.

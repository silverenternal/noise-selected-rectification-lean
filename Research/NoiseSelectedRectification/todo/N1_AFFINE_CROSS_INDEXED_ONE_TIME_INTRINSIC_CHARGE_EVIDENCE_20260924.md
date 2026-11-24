# N1 affine cross-indexed one-time intrinsic charge — evidence (2026-09-24)

**Status:** passed as zero-fibre charge-accounting middleware.

`N1AffineCrossIndexedOneTimeIntrinsicCharge20260924.lean` proves the direct
route that the preceding image reassembly made available:

```text
Σ' (i,k), c i * H¹(actualCrossImage(i,k))
  ≤ intrinsicMeasure(q, affineSheet, affineSheetStratumDim, zeroFibre).
```

Each cross-image is first charged to its *own* restriction of the one common
intrinsic measure. The globally pairwise-disjoint actual image reassembly
then adds those restrictions exactly once. The proof does not bound each term
by `sliceCharge k`, so it does not repeat a canonical-child budget and does
not require a separately assumed finite or summable per-child incidence.

| Needed fact | Existing producer | Use in the new theorem | Result |
| --- | --- | --- | --- |
| Borel, global pairwise disjoint actual `(i,k)` images | `G1_2AffineCrossIndexedOneTimeImageReassembly20260924` | `measure_iUnion` for one fixed `intrinsicMeasure` | passed |
| Actual cross-image is inside canonical child `k` | `G1_2AffineJointCanonicalChildBridge20260924` | identifies its owner stratum | passed |
| Floor on the anchored image | continuous floor-refined allocation | lower-bounds density on the cross-image | passed |
| Owner-label dimension is one | `G2_2AffineSheetCanonicalLabelDimension20260924` | converts `H¹` into the owner Hausdorff measure | passed |
| One-time total charge | new theorem | product-indexed `tsum` is at most zero-fibre intrinsic mass | passed |

The prior abstraction `N1CrossIndexedMultiplicityObstruction20260924` remains
correct for the weaker route `a(i,k) ≤ sliceCharge(k)`: it proves that this
fact plus summability over `k` does not control the product sum. Its
countermodel does not apply here, because the new right-hand side is
`intrinsicMeasure(actualCrossImage(i,k))`, whose arguments are globally
disjoint before summation.

This is only source-side zero-fibre accounting. It does not produce a
positive-thickness normal-tube COV, a physical ambient-mass comparison,
coarea, tail transfer, or posterior conclusion.

## Registration and replay

The module is registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`. Replay commands:

```sh
lake build Research.NoiseSelectedRectification.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
git diff --check
```

The focused registered build, 14,494-declaration trusted-boundary replay,
full shell check, and `git diff --check` passed. The two exported declarations
print only `propext`, `Classical.choice`, and `Quot.sound`. Coverage is 537
cited / 1,153 closure / 0 missing / 0 uncovered; snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_n1_one_time_intrinsic_charge.json`,
SHA-256 `ca559e88ab9593a73316e9fd1d2b9bd49b970cddbd69673ab9b705bb429429cc`.

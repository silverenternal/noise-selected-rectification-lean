# R4 large-positive-separation uniform ratio — evidence

Date: 2026-09-24

`R4LargePositiveSeparationUniformRatio20260924.lean` defines `leftProfileConstant`, `rightProfileConstant`, `leftRootConstant`, and `rightRootConstant`, and proves `normalized_weightedMoment_le_largePositiveUniformConstant` for `m>0`, `n>0`, `L>=2`, and `α>=0`. Its conclusion bounds the literal normalized weighted moment by `leftProfileConstant m n α / leftRootConstant n + rightProfileConstant m n α / rightRootConstant m`.

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4LargePositiveSeparationUniformRatio20260924.lean
```

passes. The printed axioms for the new public theorems are only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

The registered Lake build completed 8,682 jobs. `lake env lean scripts/NSRTrustedBoundary.lean` checked 14,952 VPSP declarations, and `bash scripts/check_nsr_trusted_boundary.sh` passed. Coverage was 557 cited / 1,234 closure sources / 0 missing / 0 uncovered; snapshot: `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r4_large_positive_uniform_ratio.json`.

The module is registered in the Lake root list and `scripts/NSRTrustedBoundary.lean`. The result remains only the stated large-positive, nonnegative-weight-exponent middleware and is not full display (13)/(14).

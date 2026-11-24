# N1 affine cross-indexed finite-charge consumer — evidence (2026-09-24)

**Status:** passed locally as conditional zero-fibre accounting middleware.

`N1AffineCrossIndexedOneTimeFiniteCharge20260924.lean` exports `tsum_affineJointImage_weightedArea_lt_top_of_intrinsicMeasure_lt_top`:

```text
intrinsicMeasure(..., zeroFibre) < ∞
  → Σ' (i,k), c(i) H¹(actualCrossImage(i,k)) < ∞.
```

| Requirement | Evidence | Result |
| --- | --- | --- |
| Exact one-time cross-indexed comparison | `N1AffineCrossIndexedOneTimeIntrinsicCharge20260924` | passed predecessor |
| Same literal finite measure | explicit `hfinite` theorem argument | passed |
| Finite series conclusion | kernel proof by `lt_of_le_of_lt` | passed |
| No accidental ambient/tail promotion | semantic audit linked above | passed boundary |

Registered build completed:

```sh
lake build Research.NoiseSelectedRectification.N1AffineCrossIndexedOneTimeFiniteCharge20260924
```

It rebuilt 8,880 jobs successfully. The declaration's `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`. Full trusted-boundary replay passed with 14,611 VPSP declarations; `scripts/check_nsr_trusted_boundary.sh` passed; coverage is 545 cited / 1,182 closure / 0 missing / 0 uncovered in `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_n1_finite_charge.json`; `git diff --check` passed.

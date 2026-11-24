# G1-2 finite-area real truncation error evidence (2026-09-19)

## Kernel artifact

`G1_2FiniteAreaRealError20260919.lean` is imported by `lakefile.lean` and by
`scripts/NSRTrustedBoundary.lean`.

The file proves, under the explicit upstream identity
`assembledArea = ∑' i, contribution i` and the finite-area hypothesis
`assembledArea ≠ ∞`:

* `range_subfamily_toReal_error_nonneg`: every finite range truncation has
  nonnegative real error relative to the assembled area;
* `range_subfamily_toReal_eventually_error_lt`: for every `ε > 0`, the real
  truncation error is eventually `< ε`.

The proof uses the already kernel-checked real monotone convergence theorem and
the finite-range `ENNReal.sum ≤ tsum` bound.  No `sorryAx` is introduced (the
module reports only the standard Lean foundations `propext`, `Classical.choice`,
and `Quot.sound`).

## Scope boundary

This is a measure-level finite-truncation interface.  It does not prove that
actual NSR-S allocation pieces satisfy the upstream countable assembly,
measurability, ownership, or image hypotheses.  Therefore G1-2/G2-1 remain
`in_progress`.

## Verification commands

```sh
lake env lean Research/NoiseSelectedRectification/G1_2FiniteAreaRealError20260919.lean
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
python3 scripts/NSRAuditCoverage.py \
  --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260919.json
git diff --check
```

# N1 affine cross-indexed finite-charge consumer — blueprint (2026-09-24)

**State:** passed locally; it is a zero-fibre accounting consumer, not a normal-tube/coarea node.

## Lean-facing statement

With an affine continuous floor-refined anchored allocation `A`, coefficients `c : ℕ → ℝ≥0∞`, and the established floor inequality on each anchored floor domain, let

```text
w(i,k) = c(i) * H¹(affineJointImage(A, hnonescape, hne, (i,k))).
```

The new declaration proves

```text
intrinsicMeasure(q, affineSheet, affineSheetStratumDim, zeroFibre) < ∞
  → Σ' (i,k), w(i,k) < ∞.
```

## Predecessors and proof atoms

1. `N1AffineCrossIndexedOneTimeIntrinsicCharge20260924` proves `Σ' (i,k), w(i,k) ≤ intrinsicMeasure(..., zeroFibre)` from actual image disjointness, literal child ownership, and the `G_q` floor.
2. The new premise is the strict finiteness of that **same** intrinsic measure.
3. Transitivity of `≤` with `< ∞` proves the conclusion.

## Retirement and scope gate

Removing step 2 is invalid: `N1GlobalAssemblyBoundary20260924` gives local compact integrability without global finite mass. Replacing the conclusion by an ambient normal-tube, canonical `sliceCharge`, coarea, tail, or posterior claim is invalid because no selected-source physical COV or same-cell base-footprint transport appears in the theorem type. Those remain the separate blocked producer recorded in `N1_INTRINSIC_CHARGE_TO_TAIL_CONSUMER_BOUNDARY_20260924.md`.

# Periodic canonical nonescape: selected-source symmetry gate (2026-09-27)

Checked file: `Research/NoiseSelectedRectification/N2PeriodicCanonicalNonescapeSymmetryGate20260927.lean`.

## Exact result

For the actual `periodicNSRSSkeleton` and its Euclidean plane residual, `periodicNSRSSkeleton_residual_two_shift` proves invariance under horizontal translation by `2k`, for every integer `k`. The theorem `small_residual_two_shift_mem_compact_core` proves that every point whose residual norm is less than `1/8` can be translated by such a shift into the fixed compact rectangle `periodicFundamentalCompactCore`. Its vertical bound comes from the literal periodic residual, not from an allocation assumption.

The theorem `periodic_hasCanonicalNearLevelNonescape_of_source_two_shift_back` then derives the exact original predicate

```lean
HasCanonicalNearLevelNonescape periodicNSRSSkeleton
  periodicNSRSSkeleton_hasCleanStratumCompatibility
  periodicNSRSSkeleton_hasLocalStratumOwnership
```

from the following **unproved** premise about the actual canonical physical region:

```lean
∀ (k : ℤ) (x : Plane),
  periodicPlaneTwoShift k x ∈
    canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership →
  x ∈ canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership
```

The proof applies the established compact-core residual gap to the shifted point and then invokes this backward transport premise. The resulting positive level is `min δ (1/8)`, where `δ` is the compact-core gap. Thus the theorem is conditional; it is **not** an unconditional producer of `HasCanonicalNearLevelNonescape`.

## Precise remaining edge

`canonicalPhysicalRegion` is the union of balls centered at literal stratum points, with each radius determined by the least valid `IsReciprocalGridCanonicalOwnedCOVCell` index. That certificate includes containment in the source of the point-dependent `rankSelectedOrthogonalProductChart` local equivalence, as well as the full owned COV contract. The checked periodicity of the forward map, its derivative, and the residual does not identify those selected strict-IFT source neighborhoods at translated centers. It therefore does not prove equivariance of their least indices, their balls, or their union. No explicit replacement tube or affine chart is identified with this original allocation by the new theorem.

Gaussian decay can control mass in the far field but cannot establish this pointwise near-level coverage statement. To close the gate, prove the displayed backward transport directly for the literal union, or prove a sufficiently strong equivariance theorem for the complete reciprocal-grid certificates and least-index source balls. A counterexample sequence outside the literal union with residual tending to zero would instead refute the target; none is supplied here.

Focused replay: `lake env lean Research/NoiseSelectedRectification/N2PeriodicCanonicalNonescapeSymmetryGate20260927.lean` exits 0. The three printed declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears.

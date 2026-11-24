# N1 affine weighted physical intrinsic reassembly evidence (2026-09-24)

## Artifacts

- `N1AffineWeightedPhysicalIntrinsicReassembly20260924.lean`
- `todo/N1_AFFINE_WEIGHTED_PHYSICAL_INTRINSIC_REASSEMBLY_BLUEPRINT_20260924.md`
- `todo/N1_AFFINE_WEIGHTED_PHYSICAL_INTRINSIC_REASSEMBLY_SEMANTIC_AUDIT_20260924.md`

## Implemented chain

1. `affineEncodedJointImageTangentBase`
2. `affineWeightedPhysicalPairCell`
3. measurable and pairwise-disjoint cell certificates
4. finite common `affineWeightedNormalConstant`
5. exact physical mass to same-owner tangent Gaussian integral
6. pointwise tangent domination to same-cross-image weighted area
7. conditional one-time intrinsic reassembly over all pairs

## Static checks

- The source contains no `sorry` or `admit`.
- The local and global theorems use the same cell definition and physical weight.
- `Nat.pair`/`Nat.unpair` occur only in the declared encoding boundary.
- The coefficient direction is represented by two separate typed premises.
- The module is registered in `lakefile.lean` and the trusted-boundary import.

## Replay status

`passed_scoped`; registered.

The direct target build passed:

```text
lake build Research.NoiseSelectedRectification.N1AffineWeightedPhysicalIntrinsicReassembly20260924
```

The subsequent full registered-tree and trusted-boundary replays also passed;
the reachable axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

# N1 affine pointwise-weighted intrinsic reassembly evidence (2026-09-24)

## Status

`passed_scoped` by focused replay.

## Authoritative source

`Research/NoiseSelectedRectification/N1AffinePointwiseWeightedIntrinsicReassembly20260924.lean`

## Main exports

- `exists_actualZeroSlice_preimage_of_mem_affineJointImageTangentBase`
- `affineConcreteActualZeroSliceLift_mem_jointCell`
- `actualZeroSlice_affineConcreteLift_eq_horizontalParam`
- `lintegral_affineGq_horizontalParam_base_eq_crossImage`
- `lintegral_affineGq_crossImage_eq_intrinsicMeasure`
- `lintegral_tangentWeight_le_intrinsicMeasure_crossImage`
- `tsum_lintegral_tangentWeight_le_intrinsicMeasure_zeroFibre`

## Focused replay

Passed:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffinePointwiseWeightedIntrinsicReassembly20260924.lean
```

All printed theorem audits report only:

```text
propext
Classical.choice
Quot.sound
```

The subsequent full registered-tree and trusted-boundary replays passed.

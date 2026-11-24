# G2-2 affine anchored common inverse-window evidence (2026-09-24)

## Artifact

`G2_2AffineAnchoredCommonInverseWindow20260924.lean` exports:

- `affineAnchoredFrozenCoordinate`;
- `AffineAnchoredCommonInverseWindow`;
- `AffineAnchoredCommonInverseWindow.injOn_actualZeroSlice`;
- `AffineSelectedFootprintCommonWindowAlignment`;
- conversion to `AffineAnchoredBaseFootprintAlignment` and the final
  `footprint_subset_tangentCell` consumer.

## Verification

```text
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineAnchoredCommonInverseWindow20260924.lean
```

completed with exit code `0` and no warnings.  The injectivity theorem and
final footprint-containment theorem each report exactly:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorry`, custom axiom, or opaque source.  The root integrator owns
module registration and global status documents.

## Remaining concrete bridge

For the selected affine square, a future constructor must retain one common
inverse window for the exact anchored allocation label and prove:

1. its canonical base footprint's frozen coordinates stay in that window;
2. its actual-slice image lies in the same anchored physical base.

The present module then supplies injectivity and producer (1) without any
further set or map identification.

# G2-2 cross-type RN calibration evidence — 2026-09-23

## Registered source and checks

`G2_2CrossTypeRNCalibration20260923.lean` is registered in both
`FlowAArchitectureProofs` source lists and imported by
`scripts/NSRTrustedBoundary.lean`.

Focused checks passed:

```text
lake env lean Research/NoiseSelectedRectification/G2_2CrossTypeRNCalibration20260923.lean
lake build Research.NoiseSelectedRectification.G2_2CrossTypeRNCalibration20260923
lake env lean scripts/NSRTrustedBoundary.lean
```

The targeted Lake build completed 2,964 dependency jobs.  The trusted-boundary
import replay checked 13,050 VPSP declarations.  Both theorem axiom reports
contain only `propext`, `Classical.choice`, and `Quot.sound`; the source has no
`sorry` or `sorryAx`.  No global `FlowAArchitectureProofs` replay is claimed.

## Semantic result

The source closes the actual rank-selected Euclidean derivative by the checked
product-closing isometry and the checked normal--tangent ambient assembly. It
proves that the resulting ambient endomorphism has metric determinant exactly
`normalGramFactor (submersionNormalRestriction f x)`, while its inverse has
exactly its reciprocal.

Thus the valid linear COV orientation is fixed: source volume must carry the
normal-Gram factor to become raw product volume; pushing unweighted source
volume forward instead requires the reciprocal target RN density. The `WithLp`
leg has unit volume factor.

## Retained boundary

This does not produce the `hpushforward` required by
`G2_2RefinedEuclideanProductMeasureTransport20260923`.  That theorem permits
arbitrary `normalMeasure` and `tangentMeasure`; NSR-S supplies neither their
intrinsic measure definitions nor an equality calibrating their product to raw
Euclidean product volume.  Therefore no product-mass, cylinder, envelope,
base-charge, tail, or NSR-S conclusion follows.  G2-2 remains `in_progress`.

See `G2_2_CROSS_TYPE_RN_CALIBRATION_AUDIT_20260923.md` for the precise
measure-level blocker.

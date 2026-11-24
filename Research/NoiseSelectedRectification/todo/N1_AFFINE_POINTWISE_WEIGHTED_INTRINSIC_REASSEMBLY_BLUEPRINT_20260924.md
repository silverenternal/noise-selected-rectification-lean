# N1 affine pointwise-weighted intrinsic reassembly blueprint (2026-09-24)

## Target

Replace the constant anchored coefficient in
`N1AffineCrossIndexedOneTimeIntrinsicCharge20260924` by arbitrary
pair-dependent measurable tangent weights.  Prove a local bound by the
intrinsic measure of the same cross-image and sum it once over the globally
disjoint pair family.

## Literal-map constraint

The concrete real base is

```text
affineSheetHorizontalParam ⁻¹' affineJointImage A hnonescape hne p.
```

Membership supplies, by the definition of the same `affineJointImage`, a
source tangent point in `affineJointCell ... p.1 p.2` whose literal
`actualZeroSlice` at centre `A...center p.1` equals that horizontal point.
Choose and name this point as `affineConcreteActualZeroSliceLift`.

## Atomic route

1. Prove the lift lies in the same joint cell and its actual zero slice equals
   the concrete horizontal parameter point.
2. Transport the measurable closed-grid `G_q` density from the concrete base
   to the same cross-image using the registered horizontal isometry and its
   exact pushforward measure.
3. Unfold the one-stratum affine `intrinsicMeasure` and prove this ambient
   weighted `H¹` integral equals the intrinsic measure of that cross-image.
4. Apply pointwise monotonicity for any tangent weight bounded by `G_q` at the
   literal actual-zero-slice lift.
5. Sum the local bounds and use the existing pairwise cross-image measure
   reassembly.

## Boundary

Do not claim the selected `actualZeroSlice` is globally measure-preserving on
the full `affineJointCell`: the allocation API does not retain that theorem.
The integration measure is the already certified concrete real-base volume;
the actual-zero-slice lift supplies the exact pointwise semantic identity.


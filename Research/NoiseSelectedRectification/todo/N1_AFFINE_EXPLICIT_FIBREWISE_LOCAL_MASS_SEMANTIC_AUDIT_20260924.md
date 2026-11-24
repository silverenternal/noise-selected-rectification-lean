# N1 explicit fibrewise local mass semantic audit (2026-09-24)

## Verdict

`passed_scoped`.

The integration owner completed the focused serial Lean replay.

## Literal-object audit

| Role | Object | Result |
|---|---|---|
| centre | one fixed `q : affineSheetPlaneStratum ()` | unchanged across all cells |
| chart | `affineExplicitProductChart q` | same chart defining each physical pullback |
| inverse | `affineExplicitProductChartInv q` | proved measure preserving by global inverse followed by translation |
| coordinate cell | `fibrewiseDisjointifiedCoordinateCell normalWindow base n` | exactly the image of the same physical cell |
| physical cell | `affineExplicitFibrewisePhysicalCell q normalWindow base n` | exact preimage of the coordinate cell |
| coordinate density | `affineCoupledDensity p.1 p.2` | equal pointwise to the registered frozen global seed |
| physical weight | `affineExplicitFibrewisePhysicalWeight q z` | exact pullback of the preceding density through the same chart |
| normal constant | `affineUniformNormalDeterminantConstant R` | same finite constant for every index |
| right-hand charge | coefficient times Hausdorff mass of `sameCrossImage n` | no canonical-child enlargement |

## Density audit

The new physical weight satisfies the exact identity

```text
affineExplicitFibrewisePhysicalWeight q z
  = affineExplicitRawDensity (z - q).
```

For nonzero `q`, the project has no theorem identifying this translated
density with the old unshifted `affineExplicitRawDensity z`; the coupled
density depends on the tangent coordinate, so translation invariance must not
be assumed.  The local bound therefore consistently uses the translated
physical weight on every pair-owned cell.

The coordinate density is connected to the existing frozen seed by the
already checked pointwise theorem `frozenGlobalSeed_eq_affineCoupledDensity`.
No live selected inverse-COV density is introduced.

## COV audit

The exact COV is derived by:

1. volume preservation of the registered global coordinate inverse;
2. volume preservation of translation by the same `q`;
3. exact inverse identities from the physical reassembly module;
4. equality of the two literal cell indicators.

Thus the physical cell, coordinate cell, chart, inverse and density are all
the objects named in the conclusion.

## Remaining premise

The actual local mass theorem still requires the exact area producer

```text
volume (disjointifyCover base n)
  <= coefficient n * euclideanHausdorffMeasure 1 (sameCrossImage n).
```

This is now the sole local geometric input.  Old canonical `sliceCharge`
cannot discharge it without losing the same-cross-image accounting.

# G2-2 affine base-footprint area-to-charge middleware — blueprint

## Phase 00: exact gap

The affine selected-square chain already constructs the literal derivative
base footprint

```lean
canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) cell
```

and the cross-indexed N1 chain already charges the literal ambient image

```lean
affineJointImage A hnonescape hne (i, k)
```

to canonical child `k`.  The existing handoff asked callers to supply the
entire weighted integral inequality between these two objects.  That hides the
smallest geometric obligation.

## Phase 01: atomic statement

Keep the same `A`, `hnonescape`, `hne`, `i`, `k`, `x`, `cell`, coefficient,
and base weight.  Split the handoff into:

1. `baseWeight t ≤ c i` on the exact base footprint;
2. `volume footprint ≤ μH[1] (affineJointImage ... (i,k))`.

Prove the weighted integral inequality by monotonicity and the constant
set-integral formula, then compose it with
`affineSelected_baseFootprint_le_sameCanonical_sliceCharge`.

## Phase 02: implementation target

`G2_2AffineBaseFootprintAreaChargeMiddleware20260924.lean` provides:

- `lintegral_affineSelected_baseFootprint_le_crossImage_of_area`;
- `affineSelected_baseFootprint_le_sameCanonical_sliceCharge_of_area`.

No global registry or parent-gate status is changed by this scoped task.


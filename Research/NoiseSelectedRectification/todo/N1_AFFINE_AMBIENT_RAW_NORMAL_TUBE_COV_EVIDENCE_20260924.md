# N1 affine ambient raw normal-tube COV evidence (2026-09-24)

## Lean atom

`G2_2AffineAmbientRawNormalTubeCOV20260924.lean` kernel-checks:

```text
lintegral_affineExplicitRawRectangle_eq_product
lintegral_affineExplicitRawRectangle_le_normal_mul_rawSameChildCharge
```

For all real `R,S`, the first theorem gives the exact ambient/product
Lebesgue identity for the explicitly pulled-back affine normal-by-tangent
rectangle.  For `0 ≤ R` and `0 ≤ S`, the second theorem bounds that ambient
mass by `ofReal (2R)` times the literal zero-normal-section charge of the
same raw physical rectangle.

The proof proves density measurability, applies the measure-preserving
explicit inverse to an indicator integrand, and simplifies the exact inverse
coordinate identities pointwise.  The focused axiom report contains only
`propext`, `Classical.choice`, and `Quot.sound`.

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineAmbientRawNormalTubeCOV20260924.lean
```

Passed on 2026-09-24.

## Scope audit

This is a real ambient positive-normal-thickness raw COV, but it remains
strictly weaker than the desired canonical same-child mass premise.  In
particular, no theorem here identifies:

1. the ambient raw rectangle with a selected strict-IFT source or a canonical
   allocated physical cell;
2. its raw coupled density with `frozenHaarPulledProductDensity`; or
3. its zero-normal tangent interval with the cross-indexed canonical
   `actualZeroSlice` area charged by
   `N1AffineCrossIndexedSliceCharge20260924`.

Consequently it proves no canonical `sliceCharge` mass inequality, tail,
coarea, posterior, or global integrability conclusion.  The two obstruction
modules named in the blueprint prevent silently adding either missing bridge.

## Registration replay

The module was registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`. The registered focused build passed. The
subsequent unified trusted-boundary replay checked 14,431 VPSP declarations;
the boundary shell check and `git diff --check` passed. Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_affine_ambient_raw_tube.json` records
537 cited / 1,142 local import-closure / 0 missing / 0 uncovered, SHA-256
`2bf7e25e00e11e34f1365328d02bd495282c57ebc121e5f0637482450ae2d38d`.

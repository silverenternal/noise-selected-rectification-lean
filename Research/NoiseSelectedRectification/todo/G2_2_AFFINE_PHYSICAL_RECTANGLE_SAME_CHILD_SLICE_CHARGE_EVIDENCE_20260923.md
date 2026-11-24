# G2-2 affine raw physical rectangle same-child slice-charge evidence (2026-09-23)

## Checked bridge

`G2_2AffinePhysicalRectangleSliceCharge20260923.lean` turns the actual
zero-normal section of the one-child raw physical affine allocation into a
named measure-theoretic charge:

```text
affinePhysicalRectangleSameChildSliceCharge R S
  = ∫⁻ t in {t | (0,t) ∈ allocation.allocated}, affineBaseWeight t dt.
```

For `0 ≤ R`, the section is proved equal to the literal tangent interval
`[-S,S]`.  For `0 ≤ R,S`, its exact weighted mass is `ofReal (2*S)`.

The central composition theorem proves on the **same allocated physical
child**:

```text
∫⁻ p in allocation.allocated, affineCoupledDensity p.1 p.2 d(volume.prod volume)
  ≤ ofReal (2*R) * affinePhysicalRectangleSameChildSliceCharge R S.
```

It combines the allocation-set equality, actual section equality, exact
section charge, and existing coupled rectangle normal-envelope bound.

## Scope boundary

This is a raw affine-coordinate physical charge.  It does not name, equal, or
bound an NSR-S `sliceCharge`; it does not identify the physical child with a
selected `localCOVCellSource` or `canonicalOwnedCoordinateSubcell`.  Thus it
is a concrete same-child charge bridge that has the *shape* required by the
finite-linear caller, while it does not instantiate that caller.

## Focused verification

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G2_2AffinePhysicalRectangleSliceCharge20260923.lean
lake build FlowAArchitectureProofs
```

The focused module prints only `propext`, `Classical.choice`, and `Quot.sound`
for all three exported statements.

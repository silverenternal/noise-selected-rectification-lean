# N2 affine promoted physical-image volume identification — evidence

## Status

**Passed scoped affine N2 atom (2026-09-26).**

`N2AffinePhysicalImageVolumeIdentification20260926.lean` is now registered in
`lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.

## Kernel-checked result

The theorem

```lean
volume_iUnion_image_affineConcreteFibrewisePhysicalCell_eq_window_prod_univ_volume
```

uses the same literal `q`, radius `R`, promoted continuous floor-refined
allocation `A`, actual `hnonescape`, and nonempty zero fibre as the preceding
image/measurability atoms.  It proves

```lean
volume (⋃ n, affineExplicitProductChart q ''
  affineConcreteFibrewisePhysicalCell q R A hnonescape hne n) =
volume (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ))
```

by rewriting through the already checked exact image reassembly theorem.  No
generic disjointified allocation or selected strict-IFT source is substituted.

## Replay

```text
lake env lean Research/NoiseSelectedRectification/N2AffinePhysicalImageVolumeIdentification20260926.lean
```

passed.  The printed declaration depends only on `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` or project axiom appears.

## Scope boundary

This is a volume identity for the exact promoted affine physical image.  It
does not identify the generic canonical physical image, prove Hausdorff
area/coarea transport, or provide the Bochner-to-`ENNReal` conversion needed
by a normalized posterior consumer.


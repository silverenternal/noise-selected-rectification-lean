# N2 affine promoted physical-image volume identification — blueprint

## Target

For one literal affine-sheet centre `q`, radius `R`, continuous
floor-refined anchored allocation `A`, actual canonical near-level witness,
and nonempty zero fibre, prove the volume of the exact promoted affine
physical-cell image union equals the expected normal-window × full-base
volume.

## Typed predecessor chain

1. `image_affineConcreteFibrewisePhysicalCell_eq_window_prod_base` identifies
   each exact image with the literal normal window times its encoded tangent
   base.
2. `iUnion_image_affineConcreteFibrewisePhysicalCell_eq_window_prod_univ`
   identifies the union set with the literal product window.
3. Apply `MeasureTheory.measure_congr` to obtain the stated volume equality.

## Literal-object guard

The theorem keeps the same promoted affine physical cells and the same
`affineExplicitProductChart` as its predecessor.  It does not replace them by
the raw explicit rectangle, the selected strict-IFT source, or the generic
canonical allocation.  It is therefore usable by a downstream N2 measure
consumer only when that consumer asks for this exact promoted affine image.

## Falsification gate

Reject the atom if it claims volume additivity without the predecessor's
pairwise-disjoint measurable image theorem, or if it upgrades the affine
identity to a generic NSR-S Hausdorff/coarea result.


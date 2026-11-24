# N1 live measure-COV subset interface semantic audit (2026-09-24)

## Literal identity

The interface reuses, without redefining or coercing to alternate objects:

- `affineAlignedPhysicalToSelectedProduct P`;
- `affineCorrectedExplicitCellMeasure P prior epsilon`;
- `affineLiveSelectedCellMeasure P prior epsilon`;
- `affineNormalizeMeasure`.

The source and target measure types remain different.  They are compared only
after the displayed physical-to-selected `Measure.map`.

## Existing theorem audit

`AffineAlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar`
has a conclusion in `ENNReal`: one physical set integral equals one product
set integral.  Its fixed `cell` is `P.cell` and its fixed product set is
`affineAlignedSelectedProductCell P`.

The desired conclusion is equality in
`Measure (AffineAlignedSelectedProductSpace P)`.  Lean cannot instantiate an
`ENNReal` equality as this measure equality.  Measure extensionality requires
the corresponding equality for every measurable selected set.

## Minimality

`HasAffineAlignedMeasurableSubsetCOV` quantifies only over measurable target
sets and compares their literal preimages.  `Measure.map_apply` and
`Measure.ext` prove it equivalent to the missing pushforward equality once
the same map is measurable.  Thus it contains neither less nor more
extensional information than the target blocker.

## Nonlinear middleware still needed

For a measurable selected set `S`, a producer from the present inverse-COV
machinery must use the physical subcell

`P.cell ∩ affineAlignedPhysicalToSelectedProduct P ⁻¹' S`.

It must prove:

1. this subcell is Borel and stays in the stored source/agreement window;
2. physical integrability inherits from `P.cell`;
3. the derivative-coordinate source is contained in the original coordinate
   source, so coordinate integrability inherits;
4. its canonical coordinate representative is exactly
   `affineAlignedSelectedProductCell P ∩ S`.

Items 3 and 4 are absent from the conclusion of the registered aligned
inverse-COV theorem.  The current module therefore records the blocker as a
precise typed family and does not mark it unconditional.

## Verification status

Root focused Lean replay passed for all three endpoints with only `propext`,
`Classical.choice`, and `Quot.sound`.  Registration and full replay remain
pending.

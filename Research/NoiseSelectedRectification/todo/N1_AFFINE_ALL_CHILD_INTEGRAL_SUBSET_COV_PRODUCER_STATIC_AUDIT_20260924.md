# N1 affine all-child integral subset-COV producer — static audit (2026-09-24)

## Scope

This is second-stage N1/G2 work.  It does not use, modify, or claim progress
from QTDS or the preceding JMAA manuscript.

## New hard theorem

`N1AffineAllChildIntegralSubsetCOVProducer20260924.lean` proves

```lean
AffineAlignedNormalTubeCOVData.hasIntegralSubsetCOV
```

which produces the exact proposition
`HasAffineAllChildIntegralSubsetCOV P prior epsilon` consumed by
`N1AffineAllChildLiveMeasureCOV20260924.lean`.

The theorem is child-independent.  It reruns
`lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct` on each
literal selected preimage

```lean
P.cell ∩ P.physicalToSelected ⁻¹' S.
```

## Literal-object audit

No transport or replacement is used:

- physical cell: `P.cell` and its literal intersection above;
- selected map: `P.physicalToSelected`;
- physical density: `P.physicalWeight prior epsilon` (definitionally the
  Gaussian-likelihood integrand supplied to the generic inverse-COV theorem);
- selected cell: `P.selectedProductCell`;
- selected density: `P.liveSelectedProductWeight prior epsilon`;
- source measure: ambient `volume`;
- target measure: the same frozen normal/tangent product Haar measure.

The supporting set theorem
`canonicalOwnedCoordinateSubcell_physicalSubset` proves the exact equality
between the canonical image of the selected physical preimage and
`P.selectedProductCell ∩ S`.

## Strengthening over the child-zero producer

The derivative-coordinate measurability premise is not forwarded as an
external assumption.  It is proved for each selected preimage from:

1. the retained canonical-cell certificate in `P.window`;
2. `measurableSet_canonicalOwnedCoordinateSubcell`;
3. the exact theorem
   `euclideanCoordinateCell_eq_preimage_canonicalOwnedCoordinateSubcell`.

Both integrability premises descend from the parent cell by literal set
inclusion.

## Verification status

Root added the exact canonical-coordinate identification import and replayed
the module serially.  `lake env lean` passed with only `propext`,
`Classical.choice`, and `Quot.sound`; the module is registered.  A full
serialized replay of the enlarged batch remains pending.

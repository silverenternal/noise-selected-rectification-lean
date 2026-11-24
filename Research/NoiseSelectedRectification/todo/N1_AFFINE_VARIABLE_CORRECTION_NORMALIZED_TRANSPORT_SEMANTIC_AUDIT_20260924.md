# N1 variable-correction normalized transport semantic audit (2026-09-24)

## Literal-object table

| Role | Object used |
|---|---|
| physical cell | `P.cell` |
| physical reference | `volume : Measure Plane` restricted to `P.cell` |
| explicit weight | `affineExplicitFibrewisePhysicalWeight (affineAnchoredStratumCenter P.R.A 0)` |
| correction | `affineAlignedPhysicalCorrection P prior epsilon` |
| physical-to-product map | `rankSelectedOrthogonalProductChart` at `P.R.A.allocation.anchored.center 0` |
| selected cell | `affineAlignedSelectedProductCell P` |
| selected reference | volume on the exact `SourceNormal × SourceTangent` product |
| selected density | `affineAlignedLiveSelectedProductWeight P prior epsilon` |
| normalizer | the total mass of the measure being normalized |

The subtype centre `affineAnchoredStratumCenter P.R.A 0` and its coerced
ambient centre are definitionally the same point.  No global explicit chart
is substituted for the selected rank chart.

## Proven equality

The corrected explicit cell measure equals the aligned physical numerator
measure because the previously proved correction factorization holds at every
ambient point.  This step is unconditional.

Given the exact typed pushforward equality `hmeasureCOV`, normalization
commutes with that same pushforward.  The proof derives equality of the two
normalizers by evaluating `hmeasureCOV` on `univ`; it does not insert an opaque
or unrelated normalizer.

## Earliest missing premise

`AffineAlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar`
equates the whole-cell physical and product integrals.  This is equality of
total masses only.  It does not state equality of the restricted weighted
measures after applying `affineAlignedPhysicalToSelectedProduct`.

The exact missing premise is therefore:

```text
Measure.map affineAlignedPhysicalToSelectedProduct
  affineCorrectedExplicitCellMeasure
= affineLiveSelectedCellMeasure
```

To derive it from the existing nonlinear inverse-COV machinery one needs a
measure-level COV, or equivalently compatible integral identities for every
measurable selected subset, with inherited inverse-agreement, integrability,
and measurability on each preimage.

## Obstruction audit

The two Dirac probability measures at zero and one have equal total mass and
are unequal on the measurable singleton `{0}`.  Hence the current total-mass
identity cannot logically imply the missing measure equality without more
structure.

## Claim boundary

The conditional theorem is an exact normalized-measure transport.  The
module does not claim the normalized measures are probability measures unless
positive finite mass is separately established, and does not claim that the
current total-integral COV proves `hmeasureCOV`.

## Verification status

Root focused Lean replay passed with only `propext`, `Classical.choice`, and
`Quot.sound`.  A single linter-only `unnecessarySimpa` cleanup was applied
afterward.  Registration and aggregate replay remain pending.

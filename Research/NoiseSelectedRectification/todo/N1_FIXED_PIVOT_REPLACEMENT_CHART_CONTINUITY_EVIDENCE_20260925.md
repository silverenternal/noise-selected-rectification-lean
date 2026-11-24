# N1 fixed-pivot replacement-chart continuity evidence (2026-09-25)

Scope: second-stage N1/G2 only.  QTDS, the rejected/transferred JMAA paper,
R4 and R7 are preceding-stage archives and are not counted here.

## Kernel-checked source

`Research/NoiseSelectedRectification/N1FixedPivotReplacementChartContinuity20260925.lean`

The module removes the final joint-regularity premise from the fixed-pivot
replacement selector.  On a fixed `StratumPivotPiece data alpha I`, it writes
the dependent normal reconstruction using the finite Cramer inverse of the
pivot derivative frame.  The resulting ambient formula is continuous in the
centre and physical point, and is proved equal pointwise to the literal
`quantitativeReplacementChart`.

The checked declarations are:

* `continuous_fixedPivotNormalPreimageValue`: the Cramer normal preimage is
  jointly continuous in centre and output coordinate;
* `fderiv_fixedPivotNormalPreimageValue` and
  `fixedPivotNormalPreimageValue_eq_normalInverse`: its derivative and inverse
  identities are exact, with no supplied inverse or chart field;
* `continuous_fixedPivotReplacementChartValue`: the ambient replacement
  formula is jointly continuous;
* `coe_orthogonalKernelCoordinate_eq_sub_fixedPivotNormalPreimageValue` and
  `quantitativeReplacementChart_eq_fixedPivotReplacementChartValue`: the
  formula agrees with the literal dependent chart;
* `hasJointContinuousFixedPivotQuantitativeReplacementChart`: every fixed
  stratum/pivot piece now satisfies the selector's joint-continuity premise;
* `measurableSet_fixedPivotFullReplacementCertificateLayer_unconditional` and
  `measurable_fixedPivotReplacementCertificateIndex_unconditional`: exact
  replacement certificate layers are Borel and their least reciprocal-grid
  index is measurable under the existing local-ownership hypothesis.

Thus the previous `HasJointContinuousFixedPivotQuantitativeReplacementChart`
premise in `N1FixedPivotReplacementSelectorBorel20260925` is discharged by an
explicit Cramer formula.  The result does not use an open graph for a
`Classical.choose`d IFT source and does not add an atlas, posterior, or
small-noise conclusion.  It is a selector/Borel middleware atom only.

## Focused verification

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1FixedPivotReplacementChartContinuity20260925.lean
```

The replay passed.  The module's printed declarations report only the
permitted foundations `[propext, Classical.choice, Quot.sound]`; no `sorryAx`
or custom axiom is present.  The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.

## Boundary

This closes the fixed-pivot replacement-selector Borel gate.  It does not
identify the replacement chart with the old selected-source chart globally,
prove a common physical `G_q` envelope, or supply N2/N3 cell limits and
posterior assembly.

# Generic actual zero-slice charge by the promoted `G_q`

Date: 2026-09-25

## Result

The checked Lean artifact
`N1GenericActualZeroSliceGqCharge20260925.lean` proves a genuine generic
same-cell bound.  It uses no affine specialization and introduces no chart
envelope or summable family.

For an owned inverse zero-slice cell, define the tangent-coordinate charge

```text
J_tangent(t) * gaussianWeight(z(t)) / normalGram(z(t)),
```

where `z(t)` is the literal actual inverse with its normal coordinate frozen
at the base value.  The theorem
`exists_owned_actualZeroSlice_principalCharge_le_gqStratumMass` proves that
its `ENNReal` integral over every measurable subcell of one derived positive
ball is bounded by

```text
closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha.
```

The only explicit compatibility input is

```text
stratumDim alpha = finrank(kernel of the frozen residual derivative).
```

This equality must remain visible because `stratumDim` is an argument of the
promoted budget and is not stored in `NSRSFibreSkeleton`.

Under `HasClosedGridIntrinsicGqBudget`, the corollary
`exists_owned_actualZeroSlice_principalCharge_ne_top_of_budget` proves that
the same actual charge has finite `ENNReal` integral on every such subcell.

## Why no tangent-Jacobian bound is required

The existing generic modules already provide the correct factorwise order:

1. `P2ActualNormalTangentCancellation` integrates the live normal Gaussian
   and cancels the frozen-residual normal Gram in the actual inverse
   Jacobian.
2. The remaining coefficient is
   `J_tangent * gaussianWeight / normalGram` at the literal zero-slice point.
3. `P2ActualWeightedSliceArea` transports `J_tangent dt` exactly to the
   project Hausdorff measure on the same image cell.
4. `gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand`
   bounds the transported principal coefficient by the same promoted
   `closedGridDerivedIntrinsicGqIntegrand`.
5. Literal ownership puts the image cell inside its declared stratum, so
   monotonicity charges it to that stratum's existing budget mass.

Thus a pointwise upper bound on `J_tangent` would be unnecessary and would
create an avoidable chart constant.  The exact area transport is stronger.

## Earliest remaining typed comparison

This closes the normal-cancelled zero-slice integrability step.  It does not
yet dominate the positive-noise density at off-zero normal coordinates.

The earliest remaining comparison is a uniform normal-offset theorem on the
same owned product cell.  It must bound the actual finite-noise COV density,
after normal rescaling or integration, by a universal normal Gaussian
constant times the zero-slice principal charge above, with every distortion
derived from the closed-grid Taylor remainder, Cramer scale, and usable
radius.  Schematically:

```text
normalIntegral(actual live COV density at t, epsilon)
  <= C_normal * J_tangent(t)
       * gaussianWeight(z(t)) / normalGram(z(t)).
```

The current generic APIs do not prove this:

- `P2ActualInverseNormalDCT` gives compact-normal convergence with a local
  continuity bound, not a noncompact normal majorant charged to `G_q`;
- `P2NSRSInverseCellProjectedGaussian` bounds a compact physical cell by a
  projected Gaussian using a chart-dependent supremum `M`, but does not
  compare `M` to the zero-slice principal charge or the closed-grid powers;
- `P2NSRSNormalGaussianIntegrability` proves integrability once the normal
  Gaussian measure is fixed, but does not supply the required nonlinear live
  multiplier comparison.

Consequently the remaining obstacle is now strictly the finite-noise
off-zero normal transport.  The tangent/Hausdorff Jacobian and limiting
zero-slice `G_q` charge are no longer missing.

## Verification

```bash
lake env lean Research/NoiseSelectedRectification/N1GenericActualZeroSliceGqCharge20260925.lean
```

The focused command passes.  Both exported theorems depend only on
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

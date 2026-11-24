# Generic actual inverse / promoted `G_q` domination boundary

Date: 2026-09-25

## Scope

This audit concerns the general NSR-S inverse chart.  It does not use the
affine specialization, translated raw laws, epsilon-dependent candidate
families, or any independent summable envelope.  No registry, ledger, or
trusted-boundary file was changed.

The checked Lean artifact is
`N1GenericActualInverseGqDominationBoundary20260925.lean`.

## What the existing generic modules prove

`P2NSRSEuclideanInverseCOV` proves square ambient change of variables for the
literal strict inverse after composition with the base derivative
equivalence.  Its density is the determinant of the actual nonlinear map;
the theorem intentionally does not identify it with a fixed-level
Hausdorff density.

`P2NSRSEuclideanInverseDifferential` proves the two-sided inverse differential
identities and the exact metric factorization.  In the notation used by the
new module,

```text
J_inverse(p) = J_tangent(p) / J_frozenResidual(p).
```

`P2ActualInverseTangentJacobian` additionally converts the determinant used
by ambient COV, after multiplication by the fixed linear-product Haar factor,
to this tangent-over-residual density.

`G2_2LocalIntrinsicGqDensityFloor20260923` proves at every positive-normal-Gram
point `s`

```text
gaussianWeight(s) / normalGram(s)
  <= closedGridDerivedIntrinsicGqIntegrand q data hC2 s.
```

The promoted `G_q` budget therefore already controls the desired principal
coefficient at the literal zero-slice point.

## Exact remaining comparison

For a raw inverse coordinate `p`, the new definition
`actualInverseZeroSlicePoint` keeps its tangent coordinate and resets its
normal coordinate to the base value.  This is the point at which the cell
must be charged to the intrinsic fibre measure.  Charging every `p` to the
single chart anchor would overcount one owner mass across a countable
refinement.

The new proposition `HasActualInverseSameCellDistortion` states exactly the
missing pointwise estimate:

```text
(J_tangent(p) / J_frozenResidual(p)) * gaussianWeight(Xi(p))
  <= C * gaussianWeight(zeroSlice(p)) / normalGram(zeroSlice(p)).
```

Here `C` must be common to the unchanged cell or to the intended uniform
family.  It is not a second envelope or a summability premise.  The intended
positive proof should derive it from the closed-grid Taylor window,
remainder, and Cramer scale already present in `G_q`.

No audited declaration currently derives this proposition.  In particular:

1. the exact inverse differential factorization is an equality, not a bound
   comparing its live frozen-residual Gram with `data.normalGram` at the
   zero-slice point;
2. compact continuity bounds used by local DCT return chart-dependent
   constants and do not charge them to the displayed closed-grid powers;
3. the existing normal Gaussian integrability theorem controls the normal
   profile after its measure has been fixed, but does not transport the joint
   inverse-chart Jacobian to the intrinsic Hausdorff measure;
4. the ambient square COV theorem does not supply the fixed-slice nonlinear
   area/coarea identity needed for that transport.

Thus the missing work is a quantitative same-cell distortion/area theorem,
not another normal Gaussian integral.

## New typed middleware

The new theorem
`actualInverseJacobian_mul_gaussianWeight_le_closedGridGq` combines:

- the exact live tangent/residual factorization;
- literal same-stratum membership of the zero-slice point;
- `HasActualInverseSameCellDistortion`; and
- the existing principal-term floor in the promoted `G_q`.

It concludes domination of the metric actual-inverse coefficient by the
same `closedGridDerivedIntrinsicGqIntegrand` evaluated at the zero-slice
point.

`haarFactor_mul_actualRawMultiplier_le_closedGridGq` is the direct COV-facing
version.  It controls the actual determinant/prior multiplier used in the
full rectangle pipeline, retaining the fixed product-Haar factor and the
genuine prior normalizing constant.

`integrableOn_of_le_same_closedGridGq` records the exact measure-theoretic
endpoint: strong measurability plus pointwise domination by an integrable
restriction of this one field gives integrability on the same measurable
cell.  It assumes no auxiliary summable family.

## Why budget integrability alone is insufficient

`gaussian_integrable_but_cancelled_live_multiplier_not_integrable` is a
kernel-checked scalar countermodel:

```text
exp(-x^2) is integrable,
exp(x^2) * exp(-x^2) = 1 is not integrable on R.
```

This is a logical counterexample to inferring integrability of an uncontrolled
live multiplier solely from integrability of the promoted field.  It is not
claimed to be an NSR-S inverse chart.  Its role is to show that a comparison
such as `HasActualInverseSameCellDistortion`, or a theorem deriving it from
the closed-grid geometry, is mathematically necessary.

## Verification

Focused command:

```bash
lake env lean Research/NoiseSelectedRectification/N1GenericActualInverseGqDominationBoundary20260925.lean
```

The command passes.  The printed theorem dependencies contain only
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

## Subsequent factorwise refinement

`N1GenericActualZeroSliceGqCharge20260925.lean` shows that the pointwise
distortion proposition above is stronger than necessary after the normal
Gaussian has been integrated.  Existing exact normal cancellation removes
the frozen-residual Gram, and the weighted zero-slice area formula transports
the remaining tangent Jacobian exactly into Hausdorff measure.  The resulting
same-cell principal charge is bounded directly by the owner stratum's
promoted `G_q` mass.  The remaining use of
`HasActualInverseSameCellDistortion` is therefore confined to a prospective
finite-noise, off-zero normal domination route; it is not needed for the
normal-cancelled zero-slice coefficient.

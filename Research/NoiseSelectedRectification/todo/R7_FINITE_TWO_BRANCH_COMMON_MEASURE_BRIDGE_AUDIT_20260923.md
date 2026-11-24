# R7 finite two-branch common-measure bridge audit — 2026-09-23

## Registered-scope candidate

`R7FiniteTwoBranchCommonMeasureBridge20260923.lean` fixes a finite model with
state space `Bool × EuclideanSpace ℝ (Fin q)` and reference measure
`Measure.count.prod volume`. Its raw density at `(s,y)` is exactly the
already-proved fixed-matrix `branchNormalKernel M s y`.

Subject to the explicit premise

```lean
Integrable (twoBranchRawDensity M) (twoBranchReferenceMeasure q)
```

the Lean file proves the joint raw-mass identity

```text
∫ raw = commonPrecisionNormalizer q M.precision
        * (branchWeight M false + branchWeight M true),
```

then proves that this normalizer is positive, that the normalized real density
is pointwise nonnegative, and that it has integral one. It also instantiates
the common-measure density-TV algebra for identical posterior/candidate raw
densities, giving TV expression zero.

## Scope and remaining boundary

This is a **fixed two-branch normal-coordinate model**. The integrability
premise has deliberately not been discharged by a new broad Gaussian claim.
No result identifies this counting-times-Lebesgue measure with a physical
`(X,Y)` posterior reference measure. No square-map Jacobian, sign
disintegration, nonlinear branch allocation, candidate posterior comparison,
or R7 tail estimate follows from this file.

Therefore this evidence can support a narrowly stated normalization lemma in
the R7 fixed-model ledger only. It does **not** change R7's
`priority_unverified` status or justify an NSR-S/general posterior claim.

## Focused verification

```sh
lake env lean Research/NoiseSelectedRectification/R7FiniteTwoBranchCommonMeasureBridge20260923.lean
rg -n '\\bsorry\\b|sorryAx' Research/NoiseSelectedRectification/R7FiniteTwoBranchCommonMeasureBridge20260923.lean
```

Both passed on 2026-09-23. The file's `#print axioms` output lists only
`propext`, `Classical.choice`, and `Quot.sound` for every theorem.

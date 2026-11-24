# R7 diagonal uniform-variation boundary — evidence (2026-09-23)

## Question audited

Does the prior Borel-setwise convergence of the finite diagonal tagged
measures imply a total-variation result in the project's APIs?

## Answer

**Not from setwise convergence and finite mass alone.**  Those hypotheses do
not identify a common density reference measure and do not, in general, imply
uniform (total-variation) convergence.  In particular, they cannot discharge
`R7PhysicalPosteriorCoordinateTVBridge20260923.physicalDensityTV`, whose
input is a real `L¹` discrepancy against an explicitly supplied common
physical measure.

The present diagonal construction has an additional proved property: each
approximant is a nested restriction of a single finite target measure followed
by the same measurable tagged map.  That domination yields a stronger,
uniform eventwise bound without making an unsupported physical-TV claim.

## Checked Lean atom

`R7DiagonalTaggedUniformVariation20260923.lean` focused-compiles with no
`sorry` and prints no nonstandard axiom.

* `r7DiagonalTaggedMeasure_le_full`:
  `r7DiagonalTaggedMeasure L beta n ≤ r7FullTaggedTargetMeasure L beta`.
* `r7DiagonalTagged_event_error_le_restrictionError`: for every Borel tagged
  event `s`,
  ```text
  full(s) - diagonal_n(s) ≤ full(univ) - diagonal_n(univ).
  ```
* `tendsto_r7DiagonalTaggedRestrictionError_zero`: the right-hand missing-mass
  bound tends to zero.

The final two results are the exact uniform measurable-event error certificate
for this dominated submeasure exhaustion.  They do **not** prove that either
measure is the full physical posterior coordinate law, nor an `L¹` density
transport, nor `physicalDensityTV` convergence.

## API boundary retained

The remaining TV gate is explicit:

1. identify a common physical reference measure;
2. construct posterior and candidate real densities on it;
3. prove the relevant map/Radon--Nikodym `L¹` transport as required by
   `R7PhysicalCoordinateL1MapTransport20260923`.

Until those data exist, the project must report the checked uniform
submeasure-exhaustion bound, not a posterior-TV theorem.

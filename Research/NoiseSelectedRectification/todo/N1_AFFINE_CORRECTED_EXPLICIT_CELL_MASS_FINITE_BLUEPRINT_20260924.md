# N1 corrected explicit aligned-cell mass finiteness blueprint (2026-09-24)

## Input

Use the exact real integrability premise already required by aligned live COV:

```text
IntegrableOn
  (fun z => (prior.normalizingConstant * gaussianWeight z)
    * residualGaussianLikelihood epsilon z)
  P.cell volume.
```

## Chain

1. The real integrand is pointwise nonnegative from prior-normalizer
   positivity and the two exponential factors.
2. `hasFiniteIntegral_iff_ofReal` converts its `IntegrableOn` premise into
   finiteness of the same `ofReal` lintegral against `volume.restrict P.cell`.
3. This lintegrand is definitionally `affineAlignedPhysicalWeight P prior epsilon`.
4. `withDensity_apply` at `univ` identifies the lintegral with the total mass
   of the aligned physical cell measure.
5. `affineCorrectedExplicitCellMeasure_eq_alignedPhysical` transfers the
   result to the exact corrected explicit measure.

## Boundary

The result proves `< ∞` and an `IsFiniteMeasure` package. It does not prove
positive total mass and does not yet assert that algebraic normalization is a
probability law.

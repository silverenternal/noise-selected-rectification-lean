# G2-2 affine-sheet Gaussian-prior evidence — 2026-09-23

**Status:** passed as the Gaussian-prior prerequisite only.

`G2_2AffineSheetGaussianPrior20260923.lean` instantiates the repository's
finite-dimensional standard Gaussian density prior for the literal
`affineSheetNSRSSkeleton : NSRSFibreSkeleton 2 1 Unit`.

It proves all of the following for the same named measure
`affineSheetStandardGaussianPrior`:

- an exact `GaussianPriorCompatibility` witness, whose density is
  `standardGaussianNormalizingConstant 2 * gaussianWeight` against ambient
  Lebesgue volume;
- `IsProbabilityMeasure affineSheetStandardGaussianPrior`;
- for every `epsilon > 0`, the corresponding actual residual posterior is a
  probability measure, using the previously proved clean-stratum certificate.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetGaussianPrior20260923.lean
```

passed. The four exported declarations report only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` is reported.

The prior is a real caller premise now. This atom does **not** provide a
canonical near-level nonescape witness, owned COV cell, coordinate-window
facts, integrability/cylinder data, frozen-Haar density envelope, normal
integral bound, or same-child slice-charge bound. Therefore it does not call
`G2_2ConcreteFiniteLinearComposition20260923`, and it proves no allocation,
tail, BL, asymptotic, or general NSR-S statement.

# N1 raw-tube cemetery: physical Gaussian to raw Hausdorff transport (2026-09-26)

`N1N2RawTubeCemeteryProductTransport20260926.lean` closes the measure-conversion step left open by `N1N2RawTubeCemeteryPhysicalCOV20260926.lean` on each certified N1 cemetery. It uses the literal cemetery `rawTubeCemetery`, its actual inverse image, and the rank-selected derivative chart. Positive normal rescaling is injective; the unscaled source is Borel under the same raw-domain continuity premise as the preceding physical COV theorem.

`cemetery_physicalGaussian_eq_rawProduct` applies the already proved local Gaussian COV and fixed linear-product Haar transport, then performs normal-only affine rescaling. The resulting identity is exact: the physical cemetery Gaussian likelihood integral divided by `epsilon ^ normal finrank` equals the derived Haar factor times a set integral over the *same raw cemetery* against normal volume × tangent volume. It keeps the live inverse Jacobian in `actualRawMultiplier`; no determinant is frozen or replaced by a comparison constant.

`cemetery_rawIntegrand_eq_norm_rescaled` identifies the pointwise kernel on this domain with the norm of N1's exact `rescaledRectangleIntegrand`, using `A.tangent_subset` and positivity of the Gaussian prior density. `cemetery_physicalGaussian_eq_rawHausdorffIntegral` then replaces tangent volume by `euclideanHausdorffMeasure (stratumDim alpha)` under the explicit dimension equality `hdim`. The existing `HasExactOwnedPrincipalCells.dimension_eq i` supplies precisely this equality when an exact owned principal-cell certificate is available. Thus the final formula has normal Lebesgue × tangent Hausdorff measure, the N1 integrand, and the actual physical Gaussian integral in one statement.

This is a per-cell *real product set integral* identity. `finiteNoiseCellMass` is an iterated `ℝ≥0∞` integral over the entire tangent cell, so a restricted-cemetery Tonelli and real/`ℝ≥0∞` identification is still needed to state it directly as a bound on that named mass. The per-cell identities alone cannot sum against the one physical gap because different N1 chart images may overlap. The existing physical cemetery bound gives exponential suppression of each exact image; a global one-gap charge requires a bounded-overlap or disjoint physical reassembly certificate.

Focused check from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1N2RawTubeCemeteryProductTransport20260926.lean
```

The check passed. All five printed theorem audits list only `propext`, `Classical.choice`, and `Quot.sound`.

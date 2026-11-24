# Affine promoted physical region: bounded-Lipschitz integral limit (2026-09-26)

`N3AffineActualPromotedRegionBL20260926.lean` proves two successive claims
for the **genuine full affine residual posterior restricted to the canonical
promoted physical region**. Every unit bounded-Lipschitz integral of the
unnormalized restriction tends to the named zero-fibre Gaussian integral.
The same region's true posterior mass tends to one and is eventually positive;
its **renormalized conditional posterior** is eventually a probability
measure and has the same physical bounded-Lipschitz limit.

The proof composes two already independent, literal statements: the complete
posterior's physical BL limit (unconditional) and the same promoted region's
complement mass limit (conditional on `hnonescape`). A reusable Lean lemma
bounds the omitted integral of every unit bounded test by the actual omitted
probability mass. A separate integral identity identifies the project's
`affineNormalizeMeasure` on this restriction with division by its *actual*
posterior region mass. The region is precisely
`nearLevelCanonicalAllocatedRegion ... hnonescape hne`, and the measure is
`residualPosteriorMeasure affineSheetNSRSSkeleton
affineSheetStandardGaussianPrior epsilon`.

Focused command:

```sh
lake env lean Research/NoiseSelectedRectification/N3AffineActualPromotedRegionBL20260926.lean
```

It passes. Both the restricted-integral theorem and the normalized BL theorem
print only `propext`, `Classical.choice`, and `Quot.sound`. This closes a
same-region conditional-posterior law **under `hnonescape`**; it does not
prove that premise, nonlinear physical transport, or generic NSR-S.

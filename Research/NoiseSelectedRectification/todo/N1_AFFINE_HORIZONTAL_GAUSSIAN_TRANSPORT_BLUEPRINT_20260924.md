# N1 affine horizontal Gaussian transport — blueprint (2026-09-24)

## Exact target

For `affineSheetNSRSSkeleton`, define the actual horizontal map
`affineSheetHorizontalParam : ℝ → NSRSAmbient 2`, prove it is an isometry with
range exactly `zeroFibre`, and transport the actual skeleton Gaussian factor
to restricted intrinsic `euclideanHausdorffMeasure 1` on that fibre.

## Method

The horizontal unit basis parametrizes `(s,0)`. Its isometry gives an exact
Hausdorff pushforward identity; one-dimensional Euclidean Hausdorff measure
on `ℝ` is Lebesgue volume. The literal pullback Gaussian is
`exp (-(s^2)/2)`, so Mathlib's scalar Gaussian integrability applies.

## Failure gate

This proves only the Gaussian factor. It cannot prove the closed-grid `G_q`
budget until every remaining live factor has a matching global upper bound and
the product is identified on this same measure.

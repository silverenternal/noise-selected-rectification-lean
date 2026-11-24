# Generic common-frame standard Gaussian normal small-ball evidence (2026-09-27)

`N2GenericStandardGaussianNormalSmallBall20260927.lean` closes the **normal small-ball premise** of `N2GenericRetractionCommonFrameTail20260927.exists_eventual_selected_gaussian_tail_of_source_retraction` for the standard one-dimensional Gaussian normal marginal. Set `normal := gaussianReal 0 1`, `a0 := 0`, `q := 1`, and `D := standardGaussianNormalBallCoefficient = 2 * gaussianPDFReal 0 1 0`. The file proves `0 ≤ D` and, for every `radius > 0`,

```text
(gaussianReal 0 1) (Metric.ball 0 radius)
  ≤ ENNReal.ofReal (D * radius ^ 1).
```

The proof specializes the already verified Gaussian density-ceiling and real-ball-volume theorem `N2FlatBallOneTimeIncidenceCharge20260927.standardGaussian_normalBall_le_four_pdf0_t` at `t = radius / 2`. Thus this is a bound for the actual standard Gaussian probability measure, with an explicit coefficient, rather than an assumed estimate. Focused check: `lake env lean Research/NoiseSelectedRectification/N2GenericStandardGaussianNormalSmallBall20260927.lean` passes. The printed axioms of both declarations are only `propext`, `Classical.choice`, and `Quot.sound`.

This supplies `hD` and `hnormal` for that one Gaussian rank-one application. The generic theorem still requires its other premises for the **actual original selected cells**: a verified common product frame/physical prior identification, an open source cover and measurable selected cells, a source-preserving zero-section retraction with quantitative residual error, and a tight tangent marginal. This file does not derive those premises from the intrinsic `G_q` budget or establish generic NSR-S posterior closure.

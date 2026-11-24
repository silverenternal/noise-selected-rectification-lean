# R7 physical raw-measure finite-mass resolution (2026-09-23)

**Status:** passed, kernel checked. This replaces only the prior `blocked`
Mathlib implementation path; it does not prove Fubini normalization or the
weighted physical-coordinate pushforward.

## Registered result

`R7ScalarPhysicalPosteriorObjects20260923.lean` now proves, for every real
`L, beta`,

```lean
scalarPhysicalPosteriorRawMeasure_isFinite
scalarPhysicalRawMeasure_isFinite
```

The first says that the likelihood tilt of the independent standard-Gaussian
product prior is finite. The second transports that statement through the
already checked equality
`scalarPhysicalPosteriorRawMeasure_eq_scalarPhysicalRawMeasure`.

## Clean proof route

Let `ell(z)` be the real likelihood before `ENNReal.ofReal`. The module proves
`ell` measurable and nonnegative, and directly establishes `ell(z) ≤ 1` from
its negative-square exponential. The Gaussian product prior is made a finite
measure from its `IsProbabilityMeasure` instance. Then
`Integrable.of_bound` gives `HasFiniteIntegral ell prior`, and Mathlib’s
`isFiniteMeasure_withDensity_ofReal` gives the finite tilted measure.

This avoids the previous failed `ENNReal.toReal`/measure-domination route.
It does **not** assert that the raw product-Lebesgue density measure is
pointwise dominated by the Gaussian prior; that earlier assertion remains
retracted as recorded in `R7_RAW_MEASURE_FINITE_DOMINATION_RETRACTION_20260923.md`.

## Verification

```sh
lake env lean Research/NoiseSelectedRectification/R7ScalarPhysicalPosteriorObjects20260923.lean
lake build Research.NoiseSelectedRectification.R7ScalarPhysicalPosteriorObjects20260923
```

Both passed on 2026-09-23. The two new theorem axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`; source scan finds no
`sorry`/`sorryAx` in this module.

## Remaining boundary

Finite mass now permits construction of a normalized physical measure after
choosing and proving a positive normalizer. The unsolved next edge is the
actual Fubini equality to `scalarPhysicalIteratedNormalizer`, followed by the
weighted square/sign/rescaled-normal `Measure.map` identification. No R7 TV,
priority, Q2, or submission conclusion follows yet.

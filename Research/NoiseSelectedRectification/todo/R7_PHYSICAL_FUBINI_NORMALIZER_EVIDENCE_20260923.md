# R7 physical Fubini normalizer evidence (2026-09-23)

**Status:** passed, kernel checked.

`R7ScalarPhysicalPosteriorObjects20260923.lean` now proves

```lean
integrable_scalarPhysicalRawDensity
integral_scalarPhysicalRawDensity_eq_iterated
```

The first theorem derives integrability of the literal two-dimensional raw
density against `volume.prod volume` from the already checked finite raw
measure. The second applies `integral_prod` and the literal factorization of
`scalarPhysicalRawDensity` to prove

```text
∫_(R×R) rawDensity(x,y) dx dy
 = ∫_R gaussian(x) [∫_R gaussian(y) likelihood(x,y) dy] dx
 = scalarPhysicalIteratedNormalizer(L,beta).
```

This is an actual Tonelli/Fubini identity for the manuscript physical density,
not an assumed normalizer interface. Focused source compilation and registered
target build passed; both theorem axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`, and the module contains no `sorry` or
`sorryAx`.

It supplies neither positivity of the normalizer as a named theorem nor the
weighted `Measure.map` equality for `scalarPhysicalCoordinate`. Thus it does
not yet construct the normalized posterior or instantiate the R7 TV bridge.

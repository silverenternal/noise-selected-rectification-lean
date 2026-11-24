# N3: actual profile first-variation coefficient bounds

`N3ProfileUniformFirstVariationCoefficientBounds20260927.lean` proves, for
every actual `PeriodicSimpleRootProfile` and every unit bounded-Lipschitz
physical test, that the absolute root weighted coefficient is at most the
positive total isolated coefficient. It combines this new countable-series
bound with the previously proved sheet coefficient bound to give one
test-independent finite constant

```text
max profileSheetFirstCoefficient
    (∑' i : RootLabel profile, isolatedCellCoefficient profile i)
```

for both coefficients. The proof uses actual positive isolated-root weights,
their summability, and `tsum_of_norm_bounded`; it does not replace the
physical coefficients by arbitrary assumed functions.

This discharges the **coefficient-bound** hypothesis of
`posterior_firstVariation_uniform_of_uniform_twoTerm` for the actual profile
unit bounded-Lipschitz class. The uniform second-order numerator remainder
over that whole test class is still missing, particularly the root-box and
cemetery pieces; no uniform first correction is claimed here.

Focused `lake env lean` passed. Printed axiom sets contain only `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorry` or custom axiom.

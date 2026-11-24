# R7 finite weighted square transport — 2026-09-23

Status: **passed for weights factoring through (t=x^2) on finite positive
windows; full R7 joint weight remains open.**

`R7FiniteWeightedSquareTransport20260923.lean` proves the general measurable
identity

\[
 \operatorname{map} f\bigl(\mu.\mathrm{withDensity}(w\circ f)\bigr)
 = \operatorname{map}(f,\mu).\mathrm{withDensity}(w).
\]

It proves this directly on arbitrary measurable sets: expand both measures by
`withDensity_apply`, turn both restricted lintegrals into indicator
lintegrals, then apply `lintegral_map`.  Consequently, the already certified
positive and negative finite square-window pushforwards lift to every
measurable `ENNReal` weight `w(t)`.

The result applies to the parts of an eventual R7 branch weight that depend
only on `x²`.  It does not yet transport the conditional normal coordinate,
the full two-variable raw density, or the normalized physical posterior.
Thus it is a genuine weighted COV component, not the claimed R7 physical
coordinate theorem.

Focused check passed:

```sh
lake env lean Research/NoiseSelectedRectification/R7FiniteWeightedSquareTransport20260923.lean
```

All printed theorem boundaries contain only `propext`, `Classical.choice`,
and `Quot.sound`.

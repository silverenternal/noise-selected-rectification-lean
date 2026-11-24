# R7 finite tagged two-branch square transport — 2026-09-23

Status: **passed on closed positive square-coordinate windows; weighted R7
transport remains open.**

`R7FiniteTaggedSquareMap20260923.lean` combines the finite positive and
negative square-window pushforwards without identifying their inverse
branches.  For `0 < a ≤ b`, it proves

\[
 \operatorname{map}(x\mapsto(x^2,\operatorname{sign}x))
 (\mu_+ + \mu_-)
 = \operatorname{map}(t\mapsto(t,1))\nu
   + \operatorname{map}(t\mapsto(t,-1))\nu,
\]

where `μ₊`, `μ₋` are the two Lebesgue restrictions whose square lies in
`Icc a b`, and `ν` has density `(2*sqrt t)⁻¹` on that window.  The proof uses
the actual sign equality almost everywhere on each restricted source,
`Measure.map_map`, and `Measure.map_add`.

This is a true `Measure.map` reassembly for the finite **unweighted** model.
It neither transports the R7 raw density nor applies at the origin or on the
unbounded target; it cannot itself identify the R7 posterior coordinate law.

Focused replay passed:

```sh
lake env lean Research/NoiseSelectedRectification/R7FiniteTaggedSquareMap20260923.lean
```

The three exported results report only `propext`, `Classical.choice`, and
`Quot.sound`.

# R7 full sign-labelled square pushforward audit — 2026-09-23

## Result

`R7FullSignSquarePushforward20260923.lean` kernel-checks the full **two
nonzero-branch integral** change of variables for

\[
x\longmapsto(x^2,\operatorname{sign}x).
\]

For every real-valued integrand `h`, the certified identity is

\[
 \int_{x>0}h(x^2,1)\,dx+\int_{x<0}h(x^2,-1)\,dx
 =\int_{t>0}\frac{h(t,1)}{2\sqrt t}\,dt+
   \int_{t>0}\frac{h(t,-1)}{2\sqrt t}\,dt.
\]

The file also proves that both Gaussian branch normalizers sum to
`√(π / b)` for `b > 0`.

## Scope

This establishes the genuine scalar COV needed for integrable branchwise R7
errors and shows explicitly that each branch uses `(2√t)⁻¹ dt`.  It retains
both tags; it never identifies the two inverse branches and it drops neither
the Jacobian nor the origin.

## Measure-level boundary

This is not yet an equality of `Measure.map` values for arbitrary Borel sets
or an `ENNReal` product-measure statement.  The available certified Mathlib
entry point is
`MeasureTheory.integral_comp_rpow_Ioi`, a Bochner-integral substitution
formula.  Searches of the vendored Mathlib measure/change-of-variables files
found no theorem exposing the corresponding arbitrary-`ENNReal` `Measure.map`
identity for `x ↦ x^2` on `Ioi 0`.

A future map-measure theorem must either prove that identity from a
measure-preserving/measurable-equivalence construction on `Ioi 0`, or add a
separately verified `ENNReal` change-of-variables argument.  It must then
combine two tagged restricted measures and prove that the zero fibre is null.
Until that is done, this result cannot instantiate the unconditional
`squareSignJointLaw` equality in `R7SquareSignJointLawTransport20260923.lean`.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/R7FullSignSquarePushforward20260923.lean
```

passed.  Its four exported theorems report only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx`.

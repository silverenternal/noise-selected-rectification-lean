# O2-1 local normal-chart COV bridge and its precise boundary

## Certified local identity

`P1LocalNormalChartCoV.lean` now connects the actual local implicit product
chart of a `C¹` finite-dimensional submersion to Mathlib's proved **square**
change-of-variables theorem.

For `f : R^d → R^m` regular at `x`, the existing chart has target

```text
R^m × ker(DF(x)).
```

Lean proves that this target has exactly ambient dimension `d`.  It therefore
constructs a finite-dimensional continuous linear coordinate equivalence into
`R^d`; importantly, this is only a coordinate choice and is never called
volume preserving.  Composing it with the genuine implicit chart gives an
ambient square chart.  Lean proves that it is injective on the actual
implicit-chart source and that undoing the coordinate equivalence recovers
the literal residual `f(y)` as first coordinate.

For every measurable `s` inside that source, any supplied derivative witness
for this square chart gives the verified formula

```text
∫_{chart(s)} g(w) dw = ∫_s |det Dchart(z)| g(chart(z)) dz.
```

If the following *explicit analytic certificate* is provided on `s`,

```text
|det Dchart(z)| = tangentDensity(z) · J_perp(DF(z)),
J_perp(DF(z)) = sqrt(det(DF(z) DF(z)*)),
```

then Lean rewrites the right side exactly with the canonical normal Jacobian.
A residual-observable specialization has source integrand
`tangentDensity(z) · J_perp(DF(z)) · phi(f(z))` and target integrand
`phi(residual-coordinate(w))`.

This is a real local normal-coordinate formula, including the actual
injectivity and measurable-domain hypotheses, rather than an asserted global
coarea theorem.

## Exact remaining analytic gap

The key determinant factorization above is deliberately a hypothesis.  The
current Mathlib implicit-function API constructs the local
`OpenPartialHomeomorph` and proves its first-coordinate property, but does
not expose a differentiability theorem and determinant computation for that
chart sufficient to derive
`|det Dchart| = tangentDensity · sqrt(det(DF DF*))`.  Nor does the checked
local Mathlib tree implement the nonlinear area/coarea theorem needed to turn
this one-chart identity into fibre/Hausdorff integration.

Therefore no formula here identifies `tangentDensity` with `1`, no arbitrary
target-coordinate equivalence is treated as measure preserving, and no
fibrewise posterior/disintegration conclusion is inferred.  Completing the
gap requires an independently formalized chart derivative calculation,
normal/tangent volume calibration, compatible countable atlas, and nonlinear
coarea/Hausdorff integration theorem.

## Verification

From `docs/formal_architecture_lean4`:

```bash
lake build Research.NoiseSelectedRectification.P1LocalNormalChartCoV
lake env lean scripts/NSRTrustedBoundary.lean
```

The module's printed theorem dependencies contain ordinary Mathlib logical
foundations only; it contains no unfinished proof placeholders.

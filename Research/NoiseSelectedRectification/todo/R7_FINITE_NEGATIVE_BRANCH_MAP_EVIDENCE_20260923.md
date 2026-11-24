# R7 finite negative square-branch map evidence — 2026-09-23

Status: **passed for finite positive square-coordinate windows; no full
two-branch physical transport.**

`R7FiniteNegativeBranchMap20260923.lean` supplies the sign-labelled negative
counterpart to the existing finite positive-branch result.  For a Borel
window `J`, it defines

```text
sourceNeg J = volume.restrict (Iio 0 ∩ squareMap ⁻¹' J),
target J    = (volume.withDensity ((2*sqrt t)⁻¹)).restrict J.
```

It proves `Measure.map squareMap (sourceNeg J) = target J` whenever both
restricted measures are finite.  The proof derives arbitrary-Borel indicator
identities from the checked negative sign/square integral COV and invokes the
finite indicator-to-map bridge.  For `J = Icc a b`, `0 < a ≤ b`, it proves
both finite-mass premises and exports the unconditional window theorem.

Focused verification:

```sh
lake env lean Research/NoiseSelectedRectification/R7FiniteNegativeBranchMap20260923.lean
```

passed with only `propext`, `Classical.choice`, and `Quot.sound` in each
printed axiom boundary.

This does not join the branch targets into a tagged product law, pass to an
origin-touching or unbounded window, insert the R7 raw-density weight, or
identify the nonlinear physical posterior.  It therefore advances the
finite-window square COV component only.

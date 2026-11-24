# R7 finite positive-branch map evidence — 2026-09-23

## Checked result

`R7FinitePositiveBranchMap20260923.map_square_eq_target_of_finite` proves the
positive square-coordinate measure transport for a Borel set `J`:

```lean
Measure.map squareMap (source J) = target J
```

where `source J = volume.restrict (Ioi 0 ∩ squareMap ⁻¹' J)` and `target J =
(volume.withDensity (ENNReal.ofReal ∘ squareCoordinateJacobian)).restrict J`.
Both measures are required explicitly to have finite total mass.

The proof derives all arbitrary-Borel indicator identities from the existing
positive-half-line real COV, rewrites the target through `withDensity`, and
uses the registered finite indicator-to-map theorem.  The exported theorem
has only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Boundary

`R7IccFinitePositiveBranch20260923` now discharges finite mass for the
specific closed windows `J = Icc a b` with `0 < a ≤ b`; its source support is
bounded and its Jacobian density is bounded above on that window.  This base
module remains the arbitrary-Borel conditional interface. Neither module says
anything about the negative branch, sign-labelled product law, the zero fibre,
or an R7 physical posterior. R7 remains `priority_unverified`.

## Focused reproduction

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7FinitePositiveBranchMap20260923.lean
lake build Research.NoiseSelectedRectification.R7FinitePositiveBranchMap20260923
lake env lean scripts/NSRTrustedBoundary.lean
rg -n '\bsorry\b|sorryAx' Research/NoiseSelectedRectification/R7FinitePositiveBranchMap20260923.lean
git diff --check
```

The trusted-boundary import replay passed with 13,203 VPSP declarations.

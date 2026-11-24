# R7 `Icc` finite positive-branch transport — 2026-09-23

## Checked statement

`R7IccFinitePositiveBranch20260923.map_square_source_Icc_eq_target` proves, for
real `a b` with `0 < a ≤ b`,

```lean
Measure.map squareMap (source (Icc a b)) = target (Icc a b)
```

Here `source` is `volume.restrict (Ioi 0 ∩ squareMap ⁻¹' Icc a b)` and
`target` is the `Icc a b` restriction of volume with density
`ENNReal.ofReal ((2 * sqrt t)⁻¹)`.

The source finiteness proof puts its support inside `Icc 0 (sqrt b)`.  The
target proof bounds the Jacobian on the closed window by its value at `a`,
then bounds the resulting lintegral by that constant times `volume (Icc a b)`.
Both finite-total-mass hypotheses of the preceding Borel-window map theorem
are thus discharged in Lean.

## Scope and disposition

**passed / finite positive coordinate window only.** Positivity of `a` is
essential to the bound used here. The result does not cover a window touching
zero, the unbounded positive half-line, the negative branch, a sign-labelled
joint measure, or a nonlinear R7 physical posterior. It provides no R7
normalizer, tail, TV, or parent-gate conclusion. R7 remains
`priority_unverified`.

## Focused reproduction

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7IccFinitePositiveBranch20260923.lean
lake build Research.NoiseSelectedRectification.R7IccFinitePositiveBranch20260923
rg -n '\bsorry\b|sorryAx' Research/NoiseSelectedRectification/R7IccFinitePositiveBranch20260923.lean
git diff --check
```

Focused source compilation and registered target build passed. The three
exported axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`. No global FlowA replay is claimed.

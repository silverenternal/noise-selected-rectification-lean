# N1 moving-centre continuous-radius criterion — evidence (2026-09-25)

Scope: second-stage N1/G2 only.  This evidence does not use or credit QTDS,
the rejected/transferred JMAA manuscript, R4, or R7.

## Checked module

`N1MovingCentreContinuousRadiusCriterion20260925.lean`

The module proves five concrete facts.

1. `continuousInnerRadius` is the explicit distance-to-the-complement radius
   of a moving incidence graph (with radius `1` when the complement is empty).
2. For an open graph containing every centre pair `(x,e x)`, this radius is
   continuous and strictly positive.
3. Its moving ball lies in the graph, by
   `Metric.ball_infDist_compl_subset`.
4. Applied to the literal selected-source graph, joint openness constructs the
   exact existing `ContinuousRankSelectedChartSourceRadius` structure; no new
   analytic assumption or wrapper was introduced.
5. The already registered pointwise-open/non-open family admits **no** positive
   continuous inner-radius selection.  Thus pointwise source openness plus
   centre membership is formally insufficient, rather than merely missing an
   API convenience.

## Exact remaining atom

Fixed-pivot continuity of the derivative range projector does not control the
source chosen by Mathlib's pointwise strict-IFT construction.  The source is
selected separately at each centre.  The earliest missing fact for the
**literal current chart** is therefore joint openness (or an equivalent direct
positive continuous radius whose moving balls lie in the literal chosen
sources) on each fixed-pivot/rank piece.

A parameterized quantitative IFT can instead define a new jointly varying
chart, but it does not by itself prove containment in the independently chosen
source of the current chart.  That alternative requires replacing the chart
in the downstream COV chain.

The counterexample theorem rules out deriving this input from pointwise open
sources alone.  Existing closed-grid function-value and derivative-oscillation
certificates can restrict a proposed radius, but do not prove containment in
the independently selected literal IFT sources.

## Reproduction

From the repository root:

```bash
lake build Research.NoiseSelectedRectification.N1MovingCentreQuantitativeSource20260925
lake env lean Research/NoiseSelectedRectification/N1MovingCentreContinuousRadiusCriterion20260925.lean
```

The focused Lean check succeeds.  Every printed theorem uses only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears.

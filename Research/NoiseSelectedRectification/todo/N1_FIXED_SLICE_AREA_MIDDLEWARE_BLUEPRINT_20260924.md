# N1 same-chart fixed-slice area middleware — blueprint (2026-09-24)

## Exact question

Can a downstream Lean consumer receive the actual fixed inverse-chart slice
together with every hypothesis needed by the checked injective area route,
without rebuilding radii from unrelated local lemmas?

## Producer and target

The producer is
`P2FixedChartAreaFormula.exists_owned_inverseTangentSlice_injective_area_interface`.
For a literal owned stratum point, it chooses one positive closed tangent-ball
radius.  Each measurable subcell of that ball is passed to the same map
`inverseTangentSlice data hclean x` in all clauses.

The target package is:

1. continuity and `Set.InjOn` on that subcell;
2. a strict derivative at every subcell point and injectivity of that
   derivative;
3. literal selected-stratum ownership; and
4. the exact project `euclideanHausdorffMeasure` image identity with
   `inverseTangentSliceMetricJacobian`.

## Construction

Intersect three already derived radii: the fixed-slice area radius, the
area-squeeze/injectivity radius, and the same-chart C¹ radius.  Halve their
minimum so the closed cell stays in the C¹ open ball.  Use the positive metric
Jacobian window to turn nonzero rectangular `normDet` into derivative
injectivity.  Reuse the pre-existing fixed-slice area theorem for the final
measure equality.

## Failure gate

Reject the middleware if any conjunct refers to a different chart, a different
cell radius, an ambient square determinant, or a frozen normal Gram.  Reject
any conclusion about a positive-thickness normal tube, a rescaled likelihood,
the `G_q` budget, countable summation, or global Hausdorff measure.

## Replay

```text
lake env lean Research/NoiseSelectedRectification/P2FixedChartAreaFormula.lean
lake build Research.NoiseSelectedRectification.P2FixedChartAreaFormula
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

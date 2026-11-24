# N1 fixed-slice tangent-cell compactness atom

## Scope

The fixed-level inverse slice uses a closed ball in the tangent kernel of the
actual residual derivative chart. Before applying any restricted area theorem,
its domain must be a compact Borel set and must not be vacuous. This atom proves
exactly those topological facts for a positive radius.

## Lean target

`VPSP.P2N1FixedSliceTangentCellAtom.exists_compact_borel_nonempty_tangentCell`

For `r > 0`, with the chart center's tangent coordinate `tangent`, the cell
`Metric.closedBall tangent r` is compact, measurable, and nonempty.

## Boundary

This is only a domain-side topological premise. It does not assert ownership,
local injectivity, a Lipschitz bound, an area formula, a coarea formula, or a
Hausdorff-density identity.

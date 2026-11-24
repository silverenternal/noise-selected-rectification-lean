# N1 actual zero-slice literal-fibre/Hausdorff bridge

Source: `P2ActualZeroSliceLiteralHausdorff.lean`.

## Kernel theorem

`VPSP.P2ActualZeroSliceLiteralHausdorff.exists_owned_actualZeroSlice_literal_fibre_hausdorff`
returns, for every locally owned literal stratum point, one positive closed
tangent ball such that:

1. every point of the actual Euclidean zero slice satisfies the literal
   physical equation `data.forward z = data.target`;
2. every Borel tangent subcell has the exact ambient Hausdorff area identity
   with density `normalGramFactor (actualTangentMap ...)`.

The first conclusion is derived from the actual slice's local stratum
ownership and `forward_eq_target_of_mem_stratum`.  The second is the already
kernel-checked fixed-chart nonlinear area formula on the same radius.  Thus
the statement does not replace the physical fibre by a chart-defined set.

## Scope boundary

This is a fixed-normal-coordinate, one-chart result.  It does not establish
a nonlinear tube volume formula, an integration rule over changing normal
coordinates, a physical allocation estimate, or countable assembly.  In
particular it does not close the N1 normal/Hausdorff bridge by itself.

## Direct validation

From the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/P2ActualZeroSliceLiteralHausdorff.lean \
  -o /tmp/P2ActualZeroSliceLiteralHausdorff.olean
```

The check exited successfully and printed only `propext`, `Classical.choice`,
and `Quot.sound`.

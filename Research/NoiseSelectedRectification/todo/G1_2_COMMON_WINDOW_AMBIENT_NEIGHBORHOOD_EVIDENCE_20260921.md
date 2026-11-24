# G1-2 common coordinate-window ambient-neighbourhood evidence — 2026-09-21

## Registered kernel-checked atom

`G1_2CommonWindowAmbientNeighborhood20260921.lean` proves
`exists_owned_ambient_ball_zeroFibre_subset_actualZeroSlice_image`.

For an owned literal-stratum centre `x`, it combines:

1. the positive closed Euclidean coordinate common-window radius `r` from
   `exists_owned_common_euclidean_topological_zeroSlice_window`, and
2. the existing ambient COV-source ball with the preimage under the continuous
   Euclidean COV chart of the **open** coordinate ball around `p0` of radius
   `r`.

Taking the minimum of those two positive ambient radii yields `ε > 0`.  The
resulting ambient ball lies in the COV source and its chart image lies in the
open coordinate ball, hence in the registered closed common window.  For a
point in `ball x ε ∩ zeroFibre`, local fibre recognition forces its range
coordinate to be frozen.  Its tangent coordinate therefore witnesses the
point as an `actualZeroSlice` value, using the common-window inverse agreement
and the chart left inverse.

The proved inclusion is exactly

```text
ball x ε ∩ zeroFibre ⊆
  actualZeroSlice data hclean x ''
    {t | frozenCoordinate(t) ∈ closedBall p0 r}.
```

## Scope boundary

This is a fixed **owned centre** local germ.  It does not rebuild the existing
near-level/canonical allocation as these ambient balls, supply a countable
cover, prove a Borel allocation refinement, identify an allocated piece with
the image, or establish a global area/coarea conclusion.  In particular it
removes the prior coordinate-versus-ambient neighbourhood API gap locally, but
not the allocation reconstruction required to close G1-2/G2-1.

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G1_2CommonWindowAmbientNeighborhood20260921.lean
```

The printed axiom closure contains only `propext`, `Classical.choice`, and
`Quot.sound`; it contains no `sorryAx` or project-defined axiom.

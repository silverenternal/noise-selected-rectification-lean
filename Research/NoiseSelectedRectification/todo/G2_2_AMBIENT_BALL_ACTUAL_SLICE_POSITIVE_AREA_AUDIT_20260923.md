# G2-2 ambient-ball actual-slice positive-area audit (2026-09-23)

## Kernel artifact

`G2_2AmbientBallActualSlicePositiveArea20260923.lean` composes two already
separate local statements.  Its first theorem says that, for one specified
tangent ball, if

1. the actual frozen-normal slice maps that ball into
   `Metric.ball x ε ∩ data.zeroFibre`;
2. the live normal-Gram ENNReal density is measurable and bounded below by a
   specified `c > 0` throughout that tangent ball; and
3. the displayed exact Hausdorff/normal-Gram area identity holds for the
   image of that same ball,

then that actual-slice image has positive intrinsic Hausdorff measure and is
contained in the literal ambient zero-fibre ball.  The second theorem obtains
the containment ball from the owned-anchor continuity theorem, while retaining
a radius-uniform area-formula and density-floor premise.

The source was focused-compiled with:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean \
  Research/NoiseSelectedRectification/G2_2AmbientBallActualSlicePositiveArea20260923.lean
```

This succeeds.  Its printed axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`; a focused `sorry`/`sorryAx` scan is
empty.  No global architecture replay, trusted-boundary replay, source-boundary
script, or coverage snapshot is claimed by this audit.

## Scope boundary

The occupancy conclusion applies to the preimage of a **literal ambient ball**
around one owned anchor.  The theorem does not derive its normal-Gram lower
floor or its exact area identity, and it does not identify the tangent ball
with a canonical/disjointified allocation child or its fixed-rank intersection.
Thus it proves no canonical slice-charge lower bound, nonlinear product
disintegration, physical Gaussian mass, tail estimate, or NSR-S parent
conclusion.  G2-2 remains `in_progress`.

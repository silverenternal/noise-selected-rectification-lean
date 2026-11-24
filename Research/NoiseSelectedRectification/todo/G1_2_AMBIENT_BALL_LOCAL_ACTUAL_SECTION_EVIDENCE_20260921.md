# G1-2 ambient zero-fibre ball local-section evidence (2026-09-21)

## Checked statement

`G1_2AmbientBallLocalActualSection20260921.lean` proves
`exists_owned_ambient_ball_zeroFibre_local_section_graph_area`.

For one owned clean-stratum centre `x`, it produces positive radii `r`, `s`,
and `ε`.  With `p0` the Euclidean rank-selected coordinate at `x`,
`C = closedBall p0 r`, and

```text
B = Metric.ball x ε ∩ data.zeroFibre,
```

it proves all of the following in Lean:

- `B` is Borel;
- a measurable normal cell lies in `closedBall p0.snd (min (r / 2) s)`;
- every cell point has its frozen coordinate in the *same* coordinate closed
  ball `C`;
- the actual frozen-normal slice has both graph directions between the cell
  and `B`;
- the image has the established normal-Gram Hausdorff integral identity.

The radius proof takes the minimum of: the COV source radius, an ambient
preimage radius for the open coordinate ball of radius `min r0 (min (r/2) s)`,
and the fixed-source common-window radius.  The normal-coordinate bound is
proved through the explicit `WithLp.ofLp` product/distance calculation, so an
ambient open ball is not silently substituted for a coordinate closed ball.

## Scope boundary

This is a **single owned centre** theorem about the literal set
`Metric.ball x ε ∩ zeroFibre`.  It does not say that a refined allocation cell,
a least-index cell, or any arbitrary ambient subset automatically has the two
actual-slice image directions.  In particular it neither identifies an
ambient allocation cell with a slice image nor supplies a countable/global
area assembly.  G1-2 and G2-1 remain `in_progress`.

## Replay

```sh
lake env lean Research/NoiseSelectedRectification/G1_2AmbientBallLocalActualSection20260921.lean
```

The printed axiom closure is limited to `propext`, `Classical.choice`, and
`Quot.sound`.

# G2-2 affine actual selected-source fixed-radius audit (2026-09-24)

Status: **local source interface passed; fixed-radius target remains open.**

## Concrete result

`G2_2AffineSelectedSourceLocalBall20260924.lean` checks three declarations
against the actual strict-IFT chart selected by
`rankSelectedOrthogonalProductChart`:

- `affineSheet_selectedSource_isOpen`;
- `exists_affineSheet_selectedSource_ball`;
- `exists_affineSheet_selectedSource_ball_at_horizontalTranslation`.

The central result is

```lean
∀ q : affineSheetPlaneStratum (),
  ∃ r > 0, Metric.ball (q : Plane) r ⊆ chart(q).source.
```

Its proof is not an abstract model.  It applies
`OpenPartialHomeomorph.open_source`,
`mem_rankSelectedOrthogonalProductChart_source`, and
`Metric.mem_nhds_iff` to the literal affine selected chart.

## What this closes

The direct fixed-radius route has now been checked down to its first actual
constructor-facing fact: a selected source is genuinely open around every
literal affine base point.  It establishes the valid pointwise source-ball
premise needed by the generic canonical COV construction.

## Exact unresolved interface

The result retains the order `∀ q, ∃ r_q`; the required canonical-nonescape
bridge needs a common radius (equivalently, a common reciprocal-grid index).
The source API still has no declaration proving either

```lean
translation a '' chart(q).source = chart(translation a q).source
```

or direct fixed-radius containment for all `q`.  Translation geometry proves
that each translated centre has another local ball, but does not compare its
radius with the original one.  This does not say the actual source lacks such
a radius; it identifies the earliest public interface missing from a proof.

## Replay

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineSelectedSourceLocalBall20260924.lean
```

Passed on 2026-09-24.  Each printed declaration depends only on the permitted
`propext`, `Classical.choice`, and `Quot.sound` axioms.  The module is also
registered in the project build and trusted-boundary import list.

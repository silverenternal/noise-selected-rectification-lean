# G2-2 affine coordinate product rectangle (2026-09-23)

## Checked artifact

`G2_2AffineSheetProductRectangle20260923.lean` defines

```lean
normalTangentClosedRectangle q0 r =
  WithLp.toLp 2 ''
    (closedBall q0.fst (r / 2) ×ˢ closedBall q0.snd (r / 2)).
```

The rectangle is a literal raw normal-window times tangent-window product,
then transported to the Euclidean `WithLp 2` coordinate space.  It does **not**
identify the enclosing metric ball with a Cartesian product.

## Exact checked facts

For every affine-sheet stratum point, the new existential theorem obtains the
same positive radius as the registered compact coordinate COV cell and proves:

- `0 < r / 2`;
- the normal window is centred at the actual projected target coordinate;
- its normal and tangent base coordinates lie in their respective windows;
- the explicit rectangle is compact and Borel;
- the rectangle is contained in `closedBall q0 r`, hence in the actual
  Euclidean coordinate-chart target.

The central containment proof uses the explicit decomposition
`(a,b) = (a,0) + (0,b)` after `WithLp.toLp`; triangle inequality gives
`r / 2 + r / 2 = r`.  Thus it is valid for the actual `WithLp 2` transport,
without treating the ball as a product.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetProductRectangle20260923.lean
```

completed successfully.  The printed axiom reports for the two public theorems
contain only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorryAx`.

## Scope boundary

This is a coordinate-side rectangle only.  It does not show that its inverse
image is an allocated physical cylinder, establish a product decomposition of
physical volume or posterior density, prove a slice charge, or close G2-2.
Those require the still-open nonlinear inverse/physical-density and
allocation interfaces.

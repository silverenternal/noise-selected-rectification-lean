# G2-2 affine selected-square/raw-rectangle set bridge blueprint (2026-09-24)

## Exact local goal

For a displayed global-coordinate square centred at `p`, prove its ambient
pullback is contained in one literal raw rectangle after enlarging the raw
radii to `(|p.1| + δ, |p.2| + δ)`.

## Atomic route

Use the triangle inequality in each coordinate to bound a point of
`Ioo (p.j - δ) (p.j + δ)` by `|p.j| + δ`, then unfold both pullbacks through
the same `affineSheetGlobalProductCoordinate`.

## Failure gate

The raw rectangle is origin-centred and closed while the selected square is
centre-dependent and open. This atom must not be used as equality, reverse
containment, selected-source containment for the raw rectangle, a derivative
footprint relation, allocation, zero-section, density, or charge transport.

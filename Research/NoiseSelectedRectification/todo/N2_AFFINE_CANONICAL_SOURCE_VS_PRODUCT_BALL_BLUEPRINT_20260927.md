# Literal affine canonical source versus flat product-ball model

The actual affine canonical source is
`nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton ... n`.
`P2NSRSNearLevelFrozenGramInterface` identifies it with the existing
`reciprocalGridCanonicalOwnedCOVCellSource` at the selected base, and
`P2NSRSCanonicalGridCOV` defines that source as a **Euclidean ambient
metric ball** with reciprocal-grid radius. Under the global coordinate
`affineSheetGlobalProductCoordinate`, its exact physical image is therefore

```
{(a,t) : ‖pairToPlane(t,a) - base_n‖ < radius_n},
```

an open Euclidean disk in the physical normal/tangent plane. The explicit
flat model in `N2FlatBallIncidenceLocalization20260927` instead uses
`Metric.ball (0,c_n) r_n` on Lean's plain product `ℝ×ℝ`, whose metric is
the **maximum** of its component distances. That set is an open square.
Even with matching center and radius, the two sources are unequal: for
`r>0`, the point `(3r/4,3r/4)` lies in the product square but its Euclidean
norm is `3√2 r/4>r`. The first Lean target is this exact mismatch.

The second Lean target is an exact allocation transport for the true source
family: if `V_n = affineSheetGlobalProductCoordinateInv ⁻¹' U_n`, then
`affineSelectedGlobalCell hnonescape hne n = disjointifyCover V n`.
Preimages commute with the source difference and finite earlier-source
union; the global affine coordinate and its inverse are actual inverses.
This proves that least-index ownership is not an additional obstacle once
the correct *disk* source family is used.

A direct bridge from the flat **square** theorem to the actual affine cells
would require equality of parent source sets and is false. A valid repair is
to redo projection stability for the true Euclidean disks, then reuse the
one-time compact-core/product-Gaussian argument with their exact selected
allocation. The existing `N2AffineActualSelectedFiniteHeadNoiseTail20260926`
already proves the actual affine selected-tail conclusion under the explicit
`hnonescape` premise by that common-frame route; it does not justify
identifying disk parents with square parents.

Blueprint written before Lean. All three targeted statements are now proved in
`N2AffineCanonicalSourceVsProductBall20260927.lean`: disk/square mismatch,
exact disk expression for the actual source, and exact least-index transport.
Focused `lake env lean` passes; each `#print axioms` shows only `propext`,
`Classical.choice`, and `Quot.sound`. No generic nonlinear N2 claim is promoted.

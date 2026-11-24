# N1: explicit nonlinear sheet chart with an infinite-orbit COV identity

`N1PeriodicExplicitNonlinearSheetCOV20260927.lean` constructs a chart for the
**actual** periodic map `F(x,y) = (y sin(πx), y(y-1))`:

\[
H(x,y)=(y(y-1),x),\qquad U=\{(x,y):|y|<1/2\}.
\]

The first coordinate of `H` is literally the second component of `F`, so
this is a nonlinear residual-normal/tangent chart, not a coordinate swap
disconnected from the residual. The source `U` is open, lies in the explicit
physical sheet tube, and contains a radius-`1/2` ball at **every** sheet
centre `(s+2k,0)` for all `k : ℤ`. `H` is injective on `U`, measurable, `C¹`,
and has a strict Fréchet derivative there; its explicit derivative is
injective since the normal multiplier `2y-1` is nonzero on `U`. The Lean
determinant theorem identifies the true absolute Jacobian as `1-2y` on `U`;
it is at least `1/2` whenever `|y| ≤ 1/4`.

The theorem `nonlinearSheetChart_integralOn_image_eq` proves the actual
two-dimensional area/change-of-variables identity on **any Borel subcell**
of `U`, with the genuine determinant `|(fderiv H z).det|` retained. Theorem
`nonlinearSheetChart_orbit_ball_COV` specializes this identity to the same
radius-`1/2` source ball at every point of the infinite two-shift orbit.
This is an unconditional infinite-orbit COV certificate for an explicit
replacement chart.

The chart is **not** the original `rankSelectedOrthogonalProductChart`, and
none of these theorems says that its source lies in Mathlib's independently
chosen strict-IFT neighborhoods. To replace the original canonical
allocation, downstream interfaces must be re-instantiated with this chart:

`N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927.lean` now
connects the new chart to the **same original disjointified selected sheet
cells**. It intersects each cell with `U`, proves the intersections remain
Borel and pairwise disjoint, and proves the removed closed-tube boundary has
Lebesgue measure zero. Consequently
`originalSelectedOpenSheetCell_integral_eq_original` leaves every physical
selected-cell integral unchanged. The theorem
`originalSelectedSheetCell_nonlinearCOV_same_allocation` then gives an exact
Jacobian COV formula whose source integral is over the original selected
sheet cell and whose image is under the explicit new chart. This is a
same-owner, same-physical-allocation integral bridge; it is **not** an image
equality with the old selected chart.
`originalSelectedSheetCell_nonlinearCOV_explicit_jacobian` strengthens the
same formula to the concrete scalar factor `1-2y`.
The image of each original selected open-sheet cell is Borel; global
injectivity of `H` on `U` makes images of distinct original selected owners
pairwise disjoint. `originalSelectedOpenSheetCell_nonlinearImage_integral_tsum`
therefore proves countable image-side one-time integral reassembly for every
integrable image test density. This closes sheet-to-sheet multiplicity for
the new chart without changing physical owner labels.

1. The original selected-cell disjointification, physical owner labels, and
   source-side integrals can be retained. The new bridge proves this for the
   sheet restriction, including the null closed-tube boundary.
2. Replace the `localCOVCellChart` image and determinant by the new chart's
   image and the now-proved scalar Jacobian `1-2y` in image-side density
   calculations. The new COV identity is already proved cell by cell. The
   follow-up `N1PeriodicExplicitNonlinearSheetInverseDensity20260927.lean`
   supplies the exact inverse, inverse Jacobian, Gaussian envelope, and
   same-original-cell finite-noise density identity.
3. Sheet-owner image Borelness, disjointness, and countable integral
   reassembly are now proved for the new chart. The old selected-chart
   image labels cannot be reused by equality; cross-component accounting
   against isolated-root images remains. The existing
   `N2PeriodicExplicitPlaneAtlasBridge20260927.lean` provides a Plane-level
   physical allocation and complement bound, but it does not identify its
   cells with these chart images.

This replaces the selected-source uniformity obstruction only for the
explicit chart's sheet branch. It does **not** close isolated-root charts,
cross-component image accounting, endpoint-specific tails, or the
original canonical least-grid selector.

Verification: from the repository root,
`lake env lean Research/NoiseSelectedRectification/N1PeriodicExplicitNonlinearSheetCOV20260927.lean`
and
`lake env lean Research/NoiseSelectedRectification/N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927.lean`.
The displayed axiom lists contain only `propext`, `Classical.choice`, and
`Quot.sound`; there is no `sorry` or custom axiom.

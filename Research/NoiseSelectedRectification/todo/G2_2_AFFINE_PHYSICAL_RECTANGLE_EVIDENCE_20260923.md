# G2-2 affine physical rectangle evidence (2026-09-23)

## Scope

`G2_2AffinePhysicalRectangle20260923.lean` completes a finite **raw affine
coordinate-model** package on one explicitly constructed physical child.  The
child is

\[
[-R,R]_{\mathrm{normal}}\times[-S,S]_{\mathrm{tangent}}.
\]

It is an actual `StrictPhysicalTubeAllocation` with one `Unit`-labelled child,
not a priority/disjointification proxy.  For `R,S>0`, its zero-tangent normal
section contains the nonempty open interval `(-R,R)`.

## Verified statements

- `affinePhysicalRectangleAllocation_allocated` identifies the allocation's
  literal allocated set with this same rectangle.
- `normal_openInterval_nonempty_and_subset_affinePhysicalRectangle_section`
  proves positive normal thickness on that child.
- `affinePhysicalRectangle_density_envelope` proves the coupled density bound
  on the physical child.
- `affinePhysicalRectangle_sameChild_base_mass` evaluates the exact tangent
  base mass as `ofReal (2*S)` for `S ≥ 0`.
- `lintegral_affinePhysicalRectangle_coupledDensity_le_four_mul` proves the
  finite same-child product-volume mass bound `ofReal (4*R*S)` for
  nonnegative radii.

The standalone Lean check and registered `FlowAArchitectureProofs` replay
passed.  All exported declarations list only Lean's standard logical axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Boundary

This is deliberately a raw physical-coordinate certificate.  It does **not**
identify the rectangle with `canonicalOwnedCoordinateSubcell` of the affine
`NSRSFibreSkeleton`, does not prove containment in a selected
`localCOVCellSource`, and does not compare its base mass with canonical
`sliceCharge`.  Therefore it does not instantiate
`gaussianPhysical_cell_le_normalConstant_mul_sliceCharge`.

The precise missing bridge remains the selected local-COV source/allocation
identity.  Target containment and local inverse agreement cannot imply that
identity, as formally demonstrated by
`P2AllocatedRectangleLocalCOVContainmentObstruction.lean`.

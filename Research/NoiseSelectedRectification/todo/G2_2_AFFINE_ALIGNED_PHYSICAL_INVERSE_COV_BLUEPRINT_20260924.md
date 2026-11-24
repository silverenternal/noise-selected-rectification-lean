# Affine aligned physical inverse-COV blueprint (2026-09-24)

## Atomic objective

For the literal `AffineAlignedFirstNormalTubeCell P`, prove the physical
Gaussian-likelihood mass identity required by
`P.lintegral_cell_le_normalConstant_mul_sliceCharge` on exactly `P.cell`.
The right-hand side must use the derivative-selected product equivalence at
the exact anchored centre `P.R.A.allocation.anchored.center 0`, the exact
canonical owned coordinate subcell of `P.cell`, product Lebesgue measure, and
the live inverse-Jacobian density from
`lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct`.

## Predecessors and literal-object audit

* `P.cell_measurable` is measurability of the same `P.cell`.
* `P.window.criterion.square_subset_selectedSource` places that same cell in
  the source of the selected Euclidean chart at the same anchored centre.
* `P.window.criterion.canonical` and
  `P.window.criterion.square_subset_local` prove measurability of the exact
  `canonicalOwnedCoordinateSubcell ... centre P.cell`.
* The physical density is exactly
  `ofReal ((prior.normalizingConstant * gaussianWeight y) *
  residualGaussianLikelihood ... epsilon y)`.
* The coordinate density is exactly `frozenHaarPulledProductDensity e rho`,
  where `e` is the derivative-selected equivalence at the same centre and
  `rho` contains the live derivative of the same selected local inverse.

No global affine coordinate, `affineExplicitRawDensity`, synthetic
`affineRawFrozenSeed`, explicit-global cell, alternate centre, or alternate
measure occurs in this atom.

## Proof skeleton

1. Name the exact physical and live inverse-COV densities as typed
   definitions tied to `P`.
2. Derive measurability of the exact canonical product subcell from the
   retained canonical certificate and same-cell local-source containment.
3. Apply
   `lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct` with
   `P.cell_measurable` and the retained selected-source containment.
4. Keep the genuinely analytic inputs explicit: inverse agreement and `C¹`
   on a supplied coordinate window, physical and coordinate integrability,
   Euclidean coordinate-cell measurability, and live product-density
   measurability.

## Failure gate

Do not infer inverse agreement or `C¹` merely from selected-source
containment: the metric-coherent local inverse agrees with the topological
chart only as a germ unless a common window is supplied.  Do not replace the
live density by the synthetic raw seed.  If any of these substitutions is
needed, this atom is not proved.

## Acceptance

The new module must pass a focused Lean replay and `#print axioms` must show
only the repository's standard axioms.  This atom proves only the exact
physical inverse-COV equality; cylinder and density-envelope producers remain
separate.

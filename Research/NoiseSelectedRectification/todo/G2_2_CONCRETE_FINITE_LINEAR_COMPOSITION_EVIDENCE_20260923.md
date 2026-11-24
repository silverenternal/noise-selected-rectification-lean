# G2-2 concrete finite-linear composition evidence (2026-09-23)

**Status:** passed as a conditional physical-cell theorem.  It is not a
General NSR-S allocation, tail, posterior, or BL theorem.

## Checked artifact

`G2_2ConcreteFiniteLinearComposition20260923.lean` proves
`gaussianPhysical_cell_le_normalConstant_mul_sliceCharge`:

```text
∫⁻ y in cell,
  ofReal ((prior.normalizingConstant * gaussianWeight y) * likelihood ε y)
  dvolume
≤ normalConstant * sliceCharge(q, child).
```

The proof composes exactly these registered interfaces:

1. `lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct` gives the
   physical Gaussian mass as the integral of the live frozen-Haar pulled
   density on the canonical normal×tangent subcell.
2. `lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_frozenHaar_envelope`
   applies a measurable product envelope to that exact coordinate density.

The theorem carries, rather than derives, all remaining prerequisites:

- clean compatibility, ownership, canonical nonescape, a nonempty zero fibre,
  and an explicitly certified canonical owned COV cell;
- **both** `cell ⊆ localCOVCellSource` and the distinct actual
  `cell ⊆ euclideanRankSelectedProductChart.source` certificate;
- chart window/target/inverse-agreement/C1 and physical/coordinate
  integrability certificates;
- measurable canonical coordinate subcell and live Haar-density;
- a literal cylindrical normal domain, measurable normal and base factors,
  the pointwise coupled envelope, its normal integral bound, and a bound of
  its base integral by the **same** canonical slice charge.

The density is the live inverse-coordinate density multiplied by its frozen
Haar factor.  The theorem has no unweighted product-volume premise or
conclusion.

## Applicability audit

The existing affine artifacts
`G2_2AffineCoupledRectangleCertificate20260923` and
`G2_2AffineCoupledRectangleMass20260923` certify a two-real-coordinate
finite rectangle and a product-volume mass bound.  They do **not** supply an
`NSRSFibreSkeleton`, an owned canonical cell, actual chart-source containment,
a cylinder equality for that cell, or a same-child `sliceCharge` base bound.
They therefore cannot instantiate this theorem.

Likewise, the front-loaded local-ball allocation result only provides a local
neighbourhood in its new allocation.  It does not prove the charge/reassembly
bridge required here.  The least-index interior countermodel remains a
falsification of any attempted implicit interior inference.

Consequently this artifact closes precisely the blueprint's thin composition
step.  A concrete caller remains open until it provides all listed certificates
for one named finite-linear NSR-S instance.  No generic G2-2 gate changes.

## Reproduction

```sh
lake env lean Research/NoiseSelectedRectification/G2_2ConcreteFiniteLinearComposition20260923.lean
```

Output includes:

```text
VPSP.G2_2ConcreteFiniteLinearComposition20260923.gaussianPhysical_cell_le_normalConstant_mul_sliceCharge
  depends on axioms: [propext, Classical.choice, Quot.sound]
```

Thus the theorem has no `sorryAx` or custom axiom dependency.  This focused
check does not constitute registered-tree replay; the module is intentionally
not added to `lakefile.lean` or the trusted-boundary import list pending an
actual concrete caller.

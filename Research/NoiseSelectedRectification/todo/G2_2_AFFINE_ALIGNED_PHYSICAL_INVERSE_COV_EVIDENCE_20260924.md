# Affine aligned physical inverse-COV evidence (2026-09-24)

## Artifacts

* Blueprint: `G2_2_AFFINE_ALIGNED_PHYSICAL_INVERSE_COV_BLUEPRINT_20260924.md`
* Lean: `G2_2AffineAlignedPhysicalInverseCOV20260924.lean`
* Semantic audit: `G2_2_AFFINE_ALIGNED_PHYSICAL_INVERSE_COV_AUDIT_20260924.md`

## Certified declaration

* `AffineAlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar`

The module also names the exact downstream weights:

* `affineAlignedPhysicalWeight`;
* `affineAlignedLiveInverseCOVDensity`.

## Focused replay

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineAlignedPhysicalInverseCOV20260924.lean
```

Result: passed.

Trusted-boundary output:

```text
'VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924.AffineAlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar'
depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry`, `admit`, added axiom, or global-raw/canonical-cell
identification in the module.

## Exact progress

For the aligned canonical `(0,0)` selected square, the former free `hCOV`
premise is now produced by the repository's checked live Euclidean inverse-COV
theorem.  The remaining normal-tube chain starts with the explicit analytic
regularity/integrability premises listed in the semantic audit, followed by
the cylinder, live/frozen envelope, and finite normal-integral producers.


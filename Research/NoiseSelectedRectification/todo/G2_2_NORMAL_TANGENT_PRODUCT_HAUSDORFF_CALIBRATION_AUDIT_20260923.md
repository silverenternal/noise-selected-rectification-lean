# G2-2 normal–tangent product/Hausdorff calibration audit — 2026-09-23

## Checked atom

`G2_2NormalTangentProductHausdorffCalibration20260923.lean` proves three
fixed-base rectangle identities with no `sorry` axioms:

1. For `s` in the intrinsic normal space and `t` in the frozen tangent
   kernel, the Hausdorff mass of
   `rankSelectedNormalRestriction '' s`, multiplied by `volume t`, is
   `normalGram(x)` times raw product volume of `s ×ˢ t`.
2. The same statement is rewritten with product-space `volume`, exposing the
   measure used by the Fubini interface.
3. For `s : Set SourceNormal`, the Hausdorff mass of the intrinsic normal
   preimage under `rankSelectedNormalRestrictionEquiv.symm`, multiplied by
   tangent volume, is `normalGram(x)⁻¹` times the literal
   `SourceNormal × SourceTangent` product volume of `s ×ˢ t`.

The proof uses the already kernel-checked linear Hausdorff area identities,
`Measure.prod_prod`, and `Measure.volume_eq_prod`. Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2NormalTangentProductHausdorffCalibration20260923.lean
```

passed on 2026-09-23. Its printed axiom reports contain only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`.

## Exact scope

This settles the requested **linear rectangular** calibration. It supplies a
concrete interpretation of the product measure used by the G2-2 normal tube:
the forward coefficient is the normal Gram and the pullback coefficient is
its reciprocal. It also confirms that `SourceNormal` is the frozen derivative
range, while the raw intrinsic normal factor is
`submersionNormalSpace`; those types must not be silently identified.

## Still blocked

This does **not** imply the restricted-pushforward premise for a nonlinear
COV cell. A general canonical allocated cell is Borel but need not be a
normal×tangent rectangle, and no result currently proves either:

- nonlinear inverse-coordinate pushforward with the variable Jacobian/RN
  density; or
- a product disintegration of the relevant nonlinear cell measure whose
  normal conditional is the Hausdorff-calibrated measure above.

Thus the existing G2-2 parent remains `in_progress`; this atom cannot be used
to assert the unweighted `Measure.map transport (volume.restrict cell) =
normalMeasure.prod tangentMeasure` equality.

# N2 affine physical slice Hausdorff/COV transport audit (2026-09-26)

The affine positive instance already has a complete callable transport chain in
`N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.lean` (used here as a
second-stage calibration, without claiming generic allocation closure).

## Callable statements

* `N2PromotedAffineCellImageIdentification20260926.image_affineConcreteFibrewisePhysicalCell_eq_window_prod_base`
  identifies the literal chart image of each promoted physical cell with
  `affineUniformNormalWindow R ×ˢ affineEncodedJointImageTangentBase ... n`.
* `...affineConcreteFibrewisePhysicalCell_eq_inverse_image_window_prod_base`
  identifies the physical cell as the inverse chart image of that rectangle.
* `N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.lintegral_affineTangentGaussianPhysicalPairCell_le`
  gives the physical volume-weight integral bound by the finite normal-window
  determinant constant times the tangent Gaussian integral over the same-pair
  intrinsic base.
* `...lintegral_affineGq_horizontalParam_base_eq_crossImage` and
  `...lintegral_affineGq_crossImage_eq_intrinsicMeasure` identify the tangent
  base integral with the intrinsic Hausdorff-weighted zero-fibre charge.
* `...lintegral_iUnion_affineTangentGaussianPhysicalPairCell_le_intrinsicMeasure`
  reassembles the pair cells and yields the global physical mass bound by the
  normal constant times the intrinsic zero-fibre measure.

The source file compiles successfully and its declarations use only the normal
trusted boundary (`propext`, `Classical.choice`, `Quot.sound`).

## Scope boundary

This is an exact affine calibration. It does not prove the generic promoted
allocation image identity, generic Hausdorff/coarea transport, or generic
physical `Spec`; those remain conditional interfaces in the N2 ledger.

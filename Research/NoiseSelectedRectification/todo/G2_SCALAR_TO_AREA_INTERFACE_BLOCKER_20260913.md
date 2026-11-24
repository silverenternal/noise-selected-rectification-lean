# Scalar distortion to area-interface audit

`P2ENNRealDistortionScalarLimit.tendsto_upper_distortion_factor` closes the
upper factor used by `P2ContinuousJacobianComparison`:
`toNNReal(1+δ)^k * ofReal(1-δ)⁻¹ → 1`.

The symmetric lower factor is now also implemented as
`P2ENNRealDistortionScalarLimit.tendsto_lower_distortion_factor`, using local
real inverse continuity plus the ENNReal coercion/rpow chain. Both scalar
limits are kernel-checked. The remaining area-interface obligation is now
geometric: supply the normal-tube/product-Jacobian comparison before invoking
`measure_eq_of_local_comparison_tendsto_one`.

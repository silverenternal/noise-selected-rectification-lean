# R7 full-posterior joint-fibre `ENNReal` evidence

Module: `R7FullPosteriorJointFibreENNReal20260924.lean`.

The exported theorem
`taggedNormalMarginal_D_eq_normalizer_mul_outer_mul_gaussianFactor` first
uses `taggedNormalMarginal_D_eq_lintegral_jointSquareDensity`. It proves
measurability of the literal raw section, moves
`r7PhysicalNormalizerInv L beta` through the `ENNReal` integral with
`lintegral_const_mul`, invokes the positive-square raw joint-fibre theorem,
and closes the explicit factor association.

It gives a full-`D` normal marginal only on one positive square fibre. It does
not apply the escape-coordinate Jacobian or identify `q_L`, a uniform limit,
Scheffé, or TV.

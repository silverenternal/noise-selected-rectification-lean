# Actual inverse residual normal Gram blueprint

Prove the coefficient of the actual `actualRawResidual` on an F-derived owned
zero slice, not another abstract linear cancellation theorem.

At raw point `p`, put `q=toLp p`, `z=Xi q`, `B=D(derivativeRangeResidual F x)(z)`
and `L=D Xi(q) ∘ euclideanProductInl`. The chain rule gives
`D actualRawResidual(p) ∘ inl = DF(z) ∘ L`. The actual inverse differential
identity supplies `B ∘ L=id`, hence B is surjective. Its Gram projection has
`L-P_B L` in `ker B`. At an owned zero-slice point, the existing derived
kernel certificate identifies this with `ker DF(z)`, so the actual normal
map is exactly `DF|N_B ∘ frozenResidualNormalRightInverse B L`.

Apply the existing forward/residual normal-volume cancellation to obtain
`normDet(actual normal map)=data.normalGram(z)/normalGram(B|N_B)`.
Keep chain-rule and pointwise geometric steps separately reviewable; then
derive target membership, inverse germ agreement, C1 regularity and the
kernel equality on a common positive tangent radius from existing ownership
and frozen-slice theorems. Return literal stratum membership as well.

The final existence theorem selects its own justified radius. It does not
assert the result over an independently selected DCT rectangle radius or
claim the nonlinear Hausdorff area formula or countable-tail comparison.
Focused Lean check and standard-three axiom prints are required.

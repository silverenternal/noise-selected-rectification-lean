# Affine coupled normal-envelope certificate (2026-09-23)

`G2_2AffineCoupledNormalEnvelope20260923.lean` gives an explicit finite affine
model for the analytic envelope required by
`G2_2FrozenHaarCoupledNormalTube20260923`.

For `W(a,t)=exp(-((a+t)^2+t^2))`, `N(a)=exp(-a^2/2)`, and `B(t)=1`, the
kernel proves `W(a,t) ≤ N(a) B(t)`. The density remains coupled through the
cross term. The proof is the square-completion inequality
`a^2/2 ≤ (a+t)^2+t^2`.

On `[-R,R]`, it proves `∫⁻ N ≤ ofReal (2R)`, an explicit finite-window normal
constant. This is model-level analytic evidence only: it does not identify the
live NSR-S frozen-Haar density, cylinder geometry, or a base-charge bound.

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineCoupledNormalEnvelope20260923.lean
```

# R4 weighted scale algebra blueprint

Date: 2026-09-24

For a positive base `L` and real exponents `q, α`, isolate the exact scalar
identity

```text
(L^q)⁻¹ * ((L^q)⁻¹)^α = L^(-(1+α)q).
```

Specialize it to the two existing R4 coordinate scales:

```text
leftPowerScale L m n = L^(n/m),
rightPowerScale L m n = L^(m/n).
```

The resulting left and right factors are respectively
`L^(-(1+α)*(n/m))` and `L^(-(1+α)*(m/n))`.  The only mathematical premise is
`L>0`: `Real.rpow` and real division are defined for all exponents and natural
orders, so positivity of `m` or `n` is not required by this algebra atom.

This is scalar middleware only.  It contains no integral, profile estimate,
normalizer or ratio comparison, display-(13)/(14), or probability claim.

## Replay

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedWeightedScaleAlgebraAtom20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedWeightedScaleAlgebraAtom20260924
bash scripts/check_nsr_trusted_boundary.sh
```

# Frozen-Haar coupled normal-tube bridge (2026-09-23)

## Atomic statement

`G2_2FrozenHaarCoupledNormalTube20260923.lean` proves
`lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_frozenHaar_envelope`.
It takes the exact Haar-calibrated coordinate density

```lean
frozenHaarPulledProductDensity e rho
```

and proves the ambient cell bound

```text
∫⁻ cell physicalWeight ≤ normalConstant * sliceCharge n.
```

## Required, visible inputs

1. An exact physical-to-canonical coordinate integral identity (`hCOV`) with
   the frozen-Haar density. For the live NSR-S Gaussian inverse-COV density,
   `G2_2FrozenHaarGaussianDensityMatch20260923.
   lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct` supplies
   precisely this identity, subject to its refined C¹ window, integrability,
   Borel-cell, and source-containment assumptions.
2. The existing canonical-coordinate cell is cylindrical over `normalWindow`.
3. A pointwise **inequality** on that cylinder:
   `frozenHaarPulledProductDensity e rho (a,t) ≤ normalEnvelope a * baseWeight t`.
4. Measurability, a normal integral bound, and a base-footprint charge bound.

## Why this is the honest strongest current form

The frozen density includes the nonlinear inverse Jacobian, prior and
likelihood through `rho`. The Haar cancellation proves a coordinate measure
calibration, but it does not separate those terms in `(a,t)`. Consequently an
equality such as `W(a,t) = N(a) * B(t)` is neither used nor inferred. The
product *envelope* is a separate analytic/geometric obligation, and retaining
it as a hypothesis prevents a false factorization claim.

This atom alone does not establish cylinder geometry, an envelope, the
base-charge inequality, or a G2-2 tail theorem. Its status is **passed as a
conditional bridge**; G2-2 remains `in_progress`.

## Focused verification

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G2_2FrozenHaarCoupledNormalTube20260923.lean
```

The focused replay completed with only standard trusted axioms
(`propext`, `Classical.choice`, and `Quot.sound`).

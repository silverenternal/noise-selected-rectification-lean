# N1 affine coupled shear product-law evidence (2026-09-24)

## Artifacts

```text
Research/NoiseSelectedRectification/N1AffineCoupledShearProductLaw20260924.lean
Research/NoiseSelectedRectification/todo/N1_AFFINE_COUPLED_SHEAR_PRODUCT_LAW_BLUEPRINT_20260924.md
Research/NoiseSelectedRectification/todo/N1_AFFINE_COUPLED_SHEAR_PRODUCT_LAW_SEMANTIC_AUDIT_20260924.md
```

## Kernel-checked declarations

1. `affineNormalizedCoupledDensity_eq_sheared_gaussianPDF_product` proves the
   exact pointwise factorization of the normalized coupled density through
   `(a,t) ↦ (a+t,t)` into two `gaussianPDF 0 (1/2)` factors.
2. `map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod` proves
   the exact joint pushforward

   ```text
   Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure
     = (gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2)).
   ```

## Focused verification

The root agent serially ran

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineCoupledShearProductLaw20260924.lean
```

and it completed with exit code `0`. Both exported `#print axioms` checks
reported exactly

```text
[propext, Classical.choice, Quot.sound]
```

with no `sorryAx`.

## Exact consequences and boundary

Under the checked coupled law, the random variables `a+t` and `t` have the
product of two centred variance-`1/2` Gaussian laws. Their independence is
therefore a theorem of the full joint pushforward, rather than an inference
from separate marginals.

The theorem does not say that `a` and `t` are independent. It also does not by
itself export the cross moment or covariance `-1/2`; deriving those values
through Bochner integration remains a separate atom. No live selected
posterior is identified with this explicit law.

## Registration

Status: `passed_scoped; registered`.  The registered aggregate build passed
with 9,997 jobs; the transitive trusted boundary checked 16,382 VPSP
declarations using only the three standard foundations.

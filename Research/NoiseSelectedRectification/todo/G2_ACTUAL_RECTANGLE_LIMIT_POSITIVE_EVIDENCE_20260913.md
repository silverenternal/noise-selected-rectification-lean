# Actual rectangle coefficient: positivity and integrability

## Delivered endpoints

- `P2ActualRectangleLimitPositive.exists_rawRectangle_integral_lower`: under actual F-side clean stratum, ownership, Gaussian prior, stratum membership, and C1 on a positive raw rectangle, derives `c > 0` and `delta > 0` such that its finite-noise raw mass is at least `c * epsilon^normalRank`. No residual comparison or density-floor constant is assumed.
- `P2ActualRectangleLimitPositive.actualRectangleLimit_pos_of_tendsto`: reusable arbitrary-radius endpoint, taking `r > 0`, C1 on that rectangle, and its scalar DCT; concludes strict positivity and genuine limiting integrability.
- `P2ActualRectangleLimitPositive.exists_actualRectangle_positive_integrable_limit`: returns the single witness `r > 0`, its original chart-target/agreement/C1 geometry, full-normal/tangent DCT, strict positivity of `actualRectangleLimit`, and `Integrable` of the exact displayed limiting density.
- `P2ActualPhysicalRectanglePositiveLimit.exists_actualPhysicalRectangle_positive_mass_limit`: returns a single `r > 0` with strictly positive `linearProductHaarFactor eRaw * actualRectangleLimit` and convergence of actual physical Xi-rectangle likelihood mass divided by `epsilon^normalRank` to this coefficient.

## Proof audit

The comparison rectangle radius is the minimum of the original DCT radius and half of both independently derived residual-control and density-floor radii. Gaussian normal-ball scaling and positive tangent-ball volume give a positive lower bound. Actual finite-noise integrability is established from compact continuity before applying integral monotonicity. Exact normal-only affine rescaling transfers this lower bound to the DCT family. The positive limit rules out `integral_undef`, establishing genuine limiting integrability. The physical assembler consumes this same witness and uses actual local Gaussian change of variables plus the positive linear Haar factor.

The proof supports rank zero and zero Lipschitz constant. It does not identify the coefficient with intrinsic Hausdorff/Gram mass, prove countable summability, or establish the global posterior theorem.

## Validation

Focused checks of both modules succeed. All four exported endpoints use only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, placeholder theorem, or user axiom is introduced. Normal build-path `.olean`/`.ilean` files are emitted for immediate import by the parent integration task.

- `G2_ACTUAL_RECTANGLE_LIMIT_POSITIVE_CHECK_20260913.log`
- `G2_ACTUAL_PHYSICAL_RECTANGLE_POSITIVE_CHECK_20260913.log`

No ledger, build root, or parent-owned source was edited.

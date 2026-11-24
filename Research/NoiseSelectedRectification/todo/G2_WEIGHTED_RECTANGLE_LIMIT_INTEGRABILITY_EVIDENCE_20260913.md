# Full weighted rectangle limiting density: genuine integrability

## Exported interfaces

- `P2FullRectangleRescaledDCT.integrable_limit_and_tendsto_rescaledRectangleIntegral` has exactly the old generic geometric and continuity hypotheses. It returns `Integrable` of the exact full-normal/compact-tangent limiting density together with the original Tendsto.
- `P2ActualWeightedRectangleDCT.exists_actualRectangle_fullNormal_tangent_weighted_integrable_limit_le hclean howner prior alpha hx hcap` returns `exists r > 0, r <= cap`, the same chart-target/agreement/C1 certificates, then for every continuous psi both `Integrable` of its exact displayed limiting density and the original weighted Tendsto.
- The original generic DCT endpoint, the capped actual weighted endpoint, and the uncapped actual weighted endpoint retain their original signatures as projections/wrappers. No analytic proof is duplicated.

## Integrability proof

The old finite-noise measurability proof already works for every real epsilon; this stronger pointwise statement is retained. The old Gaussian bound is retained pointwise for every positive epsilon and every raw point. Its majorant is the same integrable function `B * exp(-norm(normal)^2/2) * indicator_K(tangent)`.

`aestronglyMeasurable_of_tendsto_ae` gives the limiting density's almost-everywhere strong measurability from those measurable finite-noise densities and their proved almost-everywhere limit. Norm continuity and `le_of_tendsto` pass the pointwise majorant through the positive-noise limit. `Integrable.mono'` then establishes true integrability. The existing dominated-convergence invocation supplies Tendsto as the other conjunction component.

This argument does not infer integrability from a nonzero coefficient: signed tests and exactly zero weighted coefficients are supported. No integrability premise is added for callers, and the source/tangent product is the exact density defining actualWeightedRectangleLimit. Converting volume to product volume now supplies the hypothesis needed for justified Fubini.

## Radius and quantifiers

The actual weighted strong endpoint continues to choose `min (r0/2) cap` before introducing psi. Every continuous psi shares this same radius and gets both conclusions there. The compact multiplier bound can depend on psi, as required; the geometry and radius do not.

## Validation

Both strong endpoints and all preserved wrapper endpoints compile with only `propext`, `Classical.choice`, and `Quot.sound`. Normal build-path `.olean` and `.ilean` files are emitted. Logs:

- `G2_FULL_RECTANGLE_LIMIT_INTEGRABILITY_CHECK_20260913.log`
- `G2_ACTUAL_WEIGHTED_LIMIT_INTEGRABILITY_CHECK_20260913.log`

`git diff --check` passes. No physical, ledger, or integration file was edited.

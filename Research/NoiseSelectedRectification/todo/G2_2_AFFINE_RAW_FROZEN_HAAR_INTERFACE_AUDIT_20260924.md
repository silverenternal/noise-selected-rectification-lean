# Affine raw coupled density → frozen-Haar canonical interface audit (2026-09-24)

## Claim under audit

The raw affine model has a literal physical rectangle
`affinePhysicalRectangle R S : Set (ℝ × ℝ)` and coupled density

\[
 W(a,t)=\exp(-((a+t)^2+t^2)).
\]

This audit asks whether those objects can be used as the `cell`, `rho`, and
`frozenHaarPulledProductDensity` inputs of the canonical finite-linear theorem
`G2_2ConcreteFiniteLinearComposition20260923.gaussianPhysical_cell_le_normalConstant_mul_sliceCharge`.

**Result: blocked at four concrete interfaces.**  The checked raw model is not
identified with a canonical NSR-S cell or live frozen-Haar density.  No raw
rectangle mass or raw same-child charge is used as `sliceCharge`.

## What is kernel-checked

| item | declaration | exact scope |
|---|---|---|
| Raw coupled envelope | `affinePhysicalRectangle_density_envelope` | The literal function `affineCoupledDensity p.1 p.2` on a raw set in `ℝ × ℝ` is bounded by `affineNormalEnvelope p.1 * affineBaseWeight p.2`. |
| Raw normal constant | `lintegral_affineNormalEnvelope_Icc_le` | The raw real normal interval has bound `ofReal (2*R)`. |
| Raw same-child section charge | `lintegral_affinePhysicalRectangleAllocation_le_normal_mul_sameChildSliceCharge` | The raw allocated rectangle is bounded by `ofReal (2*R)` times `affinePhysicalRectangleSameChildSliceCharge R S`. |
| Live conditional COV density | `lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct` | A supplied **canonical NSR-S physical cell**, C¹ inverse agreement window, Borel/integrability data, and measurability yield the live COV identity. |
| Conditional cell-to-charge composition | `gaussianPhysical_cell_le_normalConstant_mul_sliceCharge` | In addition it requires canonical nonescape, a canonical COV certificate, a cylinder, a product envelope for the live frozen density, and a base-footprint-to-literal-`sliceCharge` inequality. |

## Exact failure points

1. **Canonical source/cell.**  The raw rectangle has type `Set (ℝ × ℝ)` and is
   allocated by `StrictPhysicalTubeAllocation (ℝ × ℝ) Unit`.  The conditional
   COV theorem instead takes `cell : Set (NSRSAmbient 2)` together with
   `IsCanonicalOwnedCOVCell ...` and containment in the selected local chart
   source.  There is no equality, image identity, or containment theorem
   connecting `affinePhysicalRectangle R S` to
   `nearLevelCanonicalAllocatedCell`/`canonicalPhysicalRegion`.

   The affine Euclidean skeleton and prior are real registered objects, but
   canonical nonescape is still only conditional on one reciprocal grid for
   every noncompact sheet point:
   `affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid`.  The checked
   pointwise certificate cannot be logically upgraded to this uniform witness;
   see `G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924`.

2. **Common coordinate and live-density equality.**  The raw density is a
   standalone `ℝ × ℝ → ℝ≥0∞`.  The live density passed to the frozen-Haar
   theorem is the specified function `rho : NSRSAmbient 2 → ℝ≥0∞` built from
   the actual rank-selected inverse, its derivative determinant, the
   `GaussianPriorCompatibility` density, and residual likelihood.  Its
   product-coordinate version is
   `frozenHaarPulledProductDensity e rho` on
   `SourceNormal data x × SourceTangent data x`.  No theorem supplies a
   coordinate equivalence carrying the raw `(a,t)` to those types *and* the
   required pointwise pullback equality.

   The new Lean countermodel
   `G2_2AffineRawFrozenDensityIdentificationObstruction20260924` proves that
   the raw normal-times-base envelope does not determine its bounded density,
   even on the same `ℝ × ℝ` coordinate type.  Therefore square completion
   cannot supply the missing frozen-Haar equality.

3. **Canonical cylinder.**  A raw Cartesian interval product does not prove
   `IsCylindricalNormalDomain ... cell normalWindow`, whose coordinate subcell
   must be the canonical-owned coordinate subcell of the supplied physical
   `cell`.  `G2_2AffineSheetProductRectangle20260923` constructs a product
   rectangle *inside a coordinate COV ball*, but explicitly has no physical
   allocation/cylinder conclusion.  Intersecting an already disjointified cell
   with it would also require a new reassembly/charge transport proof.

4. **Base-charge transport.**  The raw charge is the integral over the raw
   zero-normal section.  The required conclusion is instead
   `∫ baseWeight ≤ sliceCharge q ... n`, where `sliceCharge` is the fixed
   least-index canonical allocated zero-fibre charge.  The registered raw
   rectangle theorem deliberately stops before this premise.  There is no
   anchored-to-canonical bridge or raw-to-canonical charge theorem.

## Negative control and re-entry contract

`zeroEnvelopeCompatibleDensity` is identically zero.  It satisfies the same
pointwise raw envelope as `affineCoupledDensity`, yet the Lean theorem
`zeroEnvelopeCompatibleDensity_ne_affineCoupledDensity` proves they differ at
`(0,0)`.  The theorem
`normal_tangent_envelope_does_not_identify_density` therefore rules out the
specific invalid inference “envelope ⇒ frozen-Haar density identification.”
It does not refute a future explicit affine COV calculation.

A valid re-entry must provide, in this order:

1. canonical nonescape plus a selected canonical physical child;
2. an actual physical-to-selected-coordinate source/cylinder identity;
3. a pointwise equality of its live `frozenHaarPulledProductDensity` with a
   concrete affine density (including Haar and inverse-Jacobian factors);
4. a base-footprint-to-the-same-child `sliceCharge` inequality.

Only then can the existing conditional composition be called.  Tail, BL,
priority, novelty, and manuscript claims remain outside this local audit.

## Replay

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineRawFrozenDensityIdentificationObstruction20260924.lean
```

The focused replay passed; registered target build completed 8,804 jobs.
`lake env lean scripts/NSRTrustedBoundary.lean` checked 14,023 VPSP
declarations, and `bash scripts/check_nsr_trusted_boundary.sh` passed with no
`sorry`, custom axiom, or opaque source.  The four declarations report only
standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

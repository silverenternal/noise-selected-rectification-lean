# G2-2 globally linear NSR-S subclass realization audit (2026-09-23)

## Scope

This audit asks a narrow question: can a literal globally linear NSR-S datum
close the chain

```
physical Gaussian cell mass
  = frozen weighted normal×tangent product mass
  <= normal constant × its own canonical slice charge
  -> finite/countable tail -> BL transport?
```

It does **not** assert this for a general NSR-S datum, nor does it identify a
local frozen derivative with a nonlinear inverse chart.

## Kernel-checked ingredients already available

| link | checked declaration | status |
|---|---|---|
| Frozen linear map to product volume | `nsrs_frozenDerivative_global_weighted_productCOV` in `G2_2FiniteLinearSubclassWeightedProductCOV20260923.lean` | proved |
| Restricted frozen linear map | `nsrs_frozenDerivative_weighted_productCOV_restrict` in the same file | proved |
| Live physical mass to Haar-pulled coordinate density | `lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct` in `G2_2FrozenHaarGaussianDensityMatch20260923.lean` | proved, requires a C1 inverse agreement window and measurability/integrability |
| Product-envelope cell charge | `lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_normalTube` in `G2_2NormalTubeSameCellChargeBridge20260921.lean` | proved, requires a cylinder, envelope, normal bound, and base-charge bound |
| Conditional tail/BL reassembly | `G2_3ActualUniformTailBLComposition20260921.lean` | proved conditional interface |

Thus the linear Haar/RN calibration is no longer an obstacle.  The remaining
step is an **actual global linear NSR-S realization** of the cell and its
allocation geometry.

## Candidate literal model

`P2AffineSheetGeometry.lean` gives the intended residual in ordinary product
coordinates:

\[
F(s,v)=v,\qquad F^{-1}(0)=\mathbb R\times\{0\},\qquad
U=\{(s,v):|v|<1\}.
\]

It proves literal nonescape of `U`, the exact normal residual, and the
pointwise Gaussian normal envelope (`affineSheet_cemetery_energy_gap`,
`affineSheetForward_verticalOffset`, and
`affineSheet_likelihood_envelope`).  This is a real affine geometry witness,
but it is not an `NSRSFibreSkeleton 2 1 Unit`: its source/target are
`ℝ × ℝ` and `ℝ`, whereas NSR-S fixes `EuclideanSpace ℝ (Fin d)` types.

The related `P2NonperiodicSheetGeometry.lean` is deliberately nonlinear in
the tangent coordinate and therefore cannot serve as the globally linear
subclass, although it supplies a useful warning that variable Gram factors
must not be frozen globally.

## Exact missing realization facts

To turn the affine sheet into the requested scoped theorem, the repository
needs all of the following, with the indicated status.

1. **Euclidean transport.** Define a skeleton by conjugating `F(s,v)=v`
   through explicit `EuclideanSpace` linear isometries; prove its singleton
   stratum is `F⁻¹(0)`, measurable, and has the clean/ownership/nonescape
   certificates.  **Missing.**  Existing affine geometry is on product types,
   so no current declaration can instantiate NSR-S directly.
2. **Global inverse identification.** Prove the rank-selected Euclidean
   coordinate and its `localInverse` agree globally with the affine inverse.
   The current local COV API supplies agreement only on an explicit window.
   **Missing.**  This cannot be replaced by the frozen linear pushforward:
   that theorem transports the derivative coordinate only.
3. **Allocation-cylinder realization.** Exhibit a measurable allocated cell
   with positive normal thickness whose canonical coordinate subcell is
   exactly `normalWindow × baseFootprint`.  The least-index canonical
   disjointification does not preserve interior/cylindrical structure; this
   is independently witnessed by
   `G2_2DisjointificationInteriorObstruction20260923.lean`.
   **Blocked for the current canonical allocation API.**
4. **Gaussian product envelope.** After (2), derive the explicit product
   density from `exp (-(s²+v²)/2)` times
   `exp (-v²/(2 ε²))`, including all normalizing constants.  This is an
   elementary affine calculation, but no NSR-S realization currently exposes
   this exact density on canonical coordinates.  **Missing.**
5. **Tail-to-BL data.** Supply a countable exhaustion with finite-head
   identity, relative tail mass, nonzero evidence, and observable bridge.
   A same-cell bound alone does not imply any of these G2-3 premises.
   **Missing.**

## Consequence for status

A *local conditional same-cell theorem* can already be obtained by composing
the first three checked interface rows once items 2--4 are supplied.  A
*global tail or BL theorem* needs item 5 as well.  Therefore no existing
linear witness closes G2-2/G2-3, and it would be false bookkeeping to mark
that parent task complete.

The shortest honest next proof is item 1: construct the `2→1` Euclidean
skeleton and prove its clean/ownership/nonescape fields.  It must then be
paired with a new non-canonical rectangular allocation (or an allocation API
extension), because the current least-index allocation cannot establish item
3.

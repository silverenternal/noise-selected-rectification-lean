# Independent semantic review: shared-rectangle weighted and normalized limits

Reviewer: g3_observable_limit. Scope: read-only source review; no source edits and no duplicate Lean build. Root owns focused compilation and axiom evidence.

## Result

No semantic defect found in the requested quantifier, positivity, transport, or normalization steps.

1. **One radius for every continuous test.** `P2ActualWeightedRectangleDCT.lean:40` places `exists r` before `forall psi` at line 45. The proof chooses `r = r0 / 2` from actual owned inverse geometry at line 62 and introduces `psi` only at line 111. Residual differentiability, zero slice, projected lower control, and base multiplier continuity are established before that introduction. For each continuous psi, its composition with the actual Xi is continuous on the same compact rectangle. The generic DCT majorant constant may depend on psi; the rectangle does not. No global boundedness of psi is required because the relevant geometry is compact.

2. **Same-radius scalar positivity.** `P2ActualWeightedPhysicalRectangle.lean:67` specializes this same weighted DCT witness to the constant function 1. Unfolding the two coefficient definitions and multiplying by 1 gives exactly the scalar actualRectangleLimit DCT. Line 73 supplies that DCT and the same hgeom C1 certificate to `actualRectangleLimit_pos_of_tendsto`. This derives positivity, without importing a second existential radius or assuming a positive coefficient.

3. **Physical transport.** The physical region is the actual Xi image of the WithLp preimage of the fixed raw rectangle. COV uses the actual ambientized inverse derivative determinant and the same Gaussian prior. At line 101, the exact linear-product transport contributes `linearProductHaarFactor eRaw` and normal-only affine scaling contributes `epsilon^normalRank x`. The test is evaluated at the actual moving Xi point before the limit and at the zero normal slice in the limiting coefficient. The tangent dimension does not enter the noise exponent. Haar orientation agrees with the pushforward identity `map volume eRaw = factor * productVolume`.

4. **Normalized local ratio.** `P2LocalRectangleNormalizedTest.lean:28` again puts the shared radius before all continuous psi. The denominator is the unweighted likelihood integral on exactly the numerator's physical region. The constant-one specialization at line 50 yields its scaled limit. At line 60, division of limits is justified by the independently proved positive product of the Haar factor and scalar coefficient. Line 61 cancels the common nonzero Haar factor. Line 64 cancels the common `epsilon^normalRank x` only on the positive-noise filter, where its nonzero condition follows from `pow_pos`; this also covers rank zero. The field identity does not require a separate pointwise nonzero denominator assumption, while the positive denominator limit already ensures eventual nonvanishing of the scaled mass.

5. **Totalized integral and scope.** The generic weighted DCT establishes actual measurability, pointwise convergence, and an integrable Gaussian-times-compact-tangent majorant for the signed continuous test multiplier. Thus the analytic convergence is not an unsupported use of totalized Bochner integral. The scalar coefficient's strict positivity additionally excludes its nonintegrable zero convention. The endpoint is correctly documented as normalization within one fixed physical rectangle; it does not identify intrinsic Hausdorff/Gram coefficients, control the exterior, or prove a global posterior limit.

## Reviewed source snapshots (SHA-256)

- `P2ActualWeightedRectangleDCT.lean`: `2383c23e5cde72eebe305f7c01b29c5361ad6a911307ae9320bb9f98eb48c3e5`
- `P2ActualWeightedPhysicalRectangle.lean`: `89851485f70c96f8ab45ee6146a8d8d338a445052866f4ae8de3e465ab08a078`
- `P2LocalRectangleNormalizedTest.lean`: `726dc275b886fea941ccd962609138de5d804ef96671679bb755ca8ab263ac57`

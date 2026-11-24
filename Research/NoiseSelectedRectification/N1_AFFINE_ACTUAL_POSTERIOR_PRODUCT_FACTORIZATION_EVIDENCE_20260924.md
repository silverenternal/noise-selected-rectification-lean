# N1 affine actual-posterior product factorization evidence (2026-09-24)

## Scope

`N1AffineActualPosteriorProductFactorization20260924.lean` proves an exact
factorization for the genuine affine-sheet `residualPosteriorMeasure` under
the registered standard Gaussian prior.  The posterior weight uses the full
ambient `energyGapEvidence`; no translated-raw or separately normalized law
is imported or identified with it.

## Semantic audit

The proof checks the following definitions literally.

- The affine forward map is `affineSheetForward (s,v) = v`.
- The Euclidean residual satisfies
  `affineSheetNSRSSkeleton.residual z = scalarToLine (planeToPair z).2`.
- The global physical coordinate is
  `affineSheetGlobalProductCoordinate z = ((planeToPair z).2,
  (planeToPair z).1)`, ordered as `(normal,tangent)`.
- The prior is `affineSheetStandardGaussianPrior`, namely the registered
  ambient `N(0,I₂)` density.
- The normalized posterior is the actual `residualPosteriorMeasure`; its
  denominator is the full prior evidence appearing in
  `residualPosteriorWeight`.

The theorem `affineSheet_residual_globalInv` proves directly that the
residual at inverse product coordinates `(a,t)` is `scalarToLine a`.
Therefore the genuine posterior weight is independent of `t` while the
standard Gaussian prior is exactly a product in the same unsheared global
coordinate.

## Main results

1. `map_affineSheetGlobalProductCoordinate_standardGaussianPrior` proves that
   the registered ambient prior pushes forward to
   `(gaussianReal 0 1).prod (gaussianReal 0 1)`.
2. `map_actualResidualPosterior_eq_normal_prod_tangent` proves the exact
   measure identity

   ```text
   map globalCoordinate actualResidualPosterior
     = affineActualNormalPosteriorFactor(epsilon) × gaussianReal(0,1).
   ```

   The normal factor retains the genuine full-evidence denominator.
3. `affineActualNormalPosteriorFactor_univ` derives normalization of that
   factor from normalization of the complete posterior.
4. `map_tangent_actualResidualPosterior` proves that the tangent marginal is
   exactly `gaussianReal 0 1` for every `epsilon > 0`.
5. `actualResidualPosterior_tangentTail_eq_standardGaussian` gives the exact
   epsilon-independent tail identity.
6. `exists_uniform_actualResidualPosterior_tangentTail_lt` gives uniform
   tangent tightness: for every positive ENNReal tolerance there is one
   natural radius which works simultaneously for every positive epsilon.

## Verification

Focused compilation from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineActualPosteriorProductFactorization20260924.lean
```

The exported `#print axioms` checks report only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

# N1 fixed affine candidate posterior-complement evidence (2026-09-24)

## Result

`N1AffineFixedCandidatePosteriorComplement20260924.lean` proves that the
genuine standard-Gaussian affine residual posterior assigns asymptotically
full mass to `affineUniformCandidateUnion`:

```text
Tendsto (fun epsilon =>
  (residualPosteriorMeasure affineSheetNSRSSkeleton
    affineSheetStandardGaussianPrior epsilon
    affineUniformCandidateUnionᶜ).toReal)
  (nhdsWithin 0 (Ioi 0)) (nhds 0).
```

The candidate union is the literal object from
`N1AffineUniformGlobalOwnedCOV20260924.lean`.  It depends only on `A`,
`hnonescape`, and `hne`; it has no prior or epsilon parameter.

## Literal set and measure alignment

The proof does not identify the fixed uniform union with the older live
candidate union.  It establishes the needed statements directly for the
fixed set.

1. `isOpen_affineUniformCandidateUnion` unfolds the fixed countable union and
   proves openness from its literal uniform triple candidates.
2. `affineTangentStandardGaussian_fixedCandidate_compl` reuses the safe-core
   Hausdorff-a.e. cover and the exact inclusion
   `iUnion_coreCrossImage_subset_affineUniformCandidateUnion` to prove that
   the fixed union has full transported tangent-Gaussian mass.
3. `exists_compact_zeroFibreHead_fixedCandidate` applies inner regularity in
   the real tangent coordinate.  Its compact head is explicitly the image of
   a compact real set under `affineSheetHorizontalParam`, hence is contained
   in both the literal zero fibre and the fixed candidate union.  Compact
   thickness is then taken inside that same fixed open union.
4. `dist_affineHorizontalProjection_eq_residualNorm` checks in the registered
   global coordinate that distance to the horizontal projection equals the
   norm of the literal residual `(planeToPair z).2`.
5. `thickening_compl_subset_residualTail_union_tangentCompl` proves the exact
   set inclusion used for the measure bound.
6. `actualPosterior_tangentPhysicalPullback` uses the exact actual-posterior
   product factorization to identify the tangent error with the transported
   standard-Gaussian head complement for every positive epsilon.
7. The normal error tends to zero by the existing genuine-posterior residual
   concentration theorem.  The two errors are combined only after the above
   literal set inclusion.

The proof uses `residualPosteriorMeasure` with
`affineSheetStandardGaussianPrior` and its full evidence.  It does not use a
translated-raw law or a separately normalized proxy.

## Verification

Focused compilation from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineFixedCandidatePosteriorComplement20260924.lean
```

All exported `#print axioms` reports contain only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

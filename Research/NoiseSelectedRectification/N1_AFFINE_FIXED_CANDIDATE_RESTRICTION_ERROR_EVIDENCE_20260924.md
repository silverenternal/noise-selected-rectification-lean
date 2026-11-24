# N1 fixed-candidate restriction error evidence (2026-09-24)

## Result

`N1AffineFixedCandidateRestrictionError20260924.lean` proves that, for every
measurable ambient event `S`, the absolute probability difference between
the genuine affine residual posterior and its restriction followed by
renormalization on `affineUniformCandidateUnion` tends to zero as
`epsilon → 0+`.

The restricted law is exactly

```text
affineNormalizeMeasure
  ((residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon).restrict
    affineUniformCandidateUnion).
```

The union is the same fixed, prior-independent and epsilon-independent set
used in `N1AffineFixedCandidatePosteriorComplement20260924.lean`.

## Middleware alignment

The registered theorem
`abs_measureReal_sub_affineNormalize_restrict_le_compl` is already generic in
an arbitrary measurable conditioning set.  Only its older affine instance is
bound to `affineC1LivePhysicalCandidateUnion`; this file does not use that
instance.

The new typed handoff is:

1. the proved fixed-union complement mass tends to zero;
2. eventually that complement probability is strictly below one;
3. `probReal_add_probReal_compl` then gives strictly positive posterior mass
   to the same fixed union;
4. the generic constant-one inequality bounds every measurable-event error
   by the genuine posterior mass of that fixed union's complement;
5. squeezing by the already proved complement limit gives the result.

Thus the event, restriction set, renormalization denominator, posterior, and
complement bound all refer to the same literal measures and sets.  No old
moving candidate union or translated-raw law enters the proof.

## Verification

Focused compilation from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineFixedCandidateRestrictionError20260924.lean
```

Both exported `#print axioms` reports contain only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

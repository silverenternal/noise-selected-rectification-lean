# N1 refined-owned sum versus the physical numerator (2026-09-24)

Scope: active second-stage N1/G2 only.  The preceding JMAA/QTDS work is not
used as evidence.

There is not yet a separate promoted second-stage manuscript file defining a
different posterior object.  The active ledger calls the missing endpoint
the "whole intended physical-posterior identification".  Accordingly, the
authoritative object for this audit is the actual-posterior API in
`P2NSRSGaussianPriorCompatibility.lean`, followed literally into the refined
caller.  Files under the preceding-stage manuscript route are not used to
upgrade this conclusion.

## Conclusion

The physical numerator which a whole-posterior theorem must normalize is the
full ambient residual numerator

```lean
priorMeasure.withDensity (fun z =>
  ENNReal.ofReal
    (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z))
```

on `Set.univ : Set Plane`.  This is the unnormalised measure underlying
`P2NSRSGaussianPriorCompatibility.residualPosteriorMeasure`: that definition
divides the same likelihood by the full ambient evidence and then forms a
`withDensity` measure over the actual prior.  It is never defined from a
selected cell or an atlas union.

By Gaussian-prior compatibility, the same numerator has the ambient-volume
density

```lean
fun z => ENNReal.ofReal
  ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
    residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
```

which is exactly `P.physicalWeight prior epsilon`.  The argument `P` is named
`_P` in the definition, so this physical weight is literally independent of
the local COV view.

The refined caller currently normalizes a different, scoped measure:

```lean
Measure.sum fun i =>
  ((affineC1LiveCoreTubeTotalCOVData
      A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
        prior epsilon).restrict
    (affineC1LiveCoreTubeOwnedCell
      (A := A) (hnonescape := hnonescape) (hne := hne)
      prior hepsilon i)
```

Let

```lean
U := ⋃ i, affineC1LiveCoreTubeOwnedCell
  (A := A) (hnonescape := hnonescape) (hne := hne)
  prior hepsilon i
```

Then the strongest literal identity currently supported by the objects is

```text
refined owned sum = full ambient residual numerator restricted to U.
```

It is not yet the full ambient numerator on `univ`.

## Exact dependency graph

```text
GaussianPriorCompatibility.prior_eq_gaussianDensity
        +
residualGaussianLikelihood
        |
        v
full ambient residual numerator N_epsilon
  = priorMeasure.withDensity(ofReal likelihood)
  = volume.withDensity(P.physicalWeight prior epsilon)
        |
        | restrict to one owned cell C_i
        v
N_epsilon.restrict C_i
        =
((volume.restrict P_i.cell).withDensity(P_i.physicalWeight ...)).restrict C_i
        |
        | C_i subset P_i.cell
        | correctedExplicitCellMeasure_eq_physical
        v
(P_i.correctedExplicitCellMeasure prior epsilon).restrict C_i
        |
        | Measure.restrict_iUnion
        | measurable C_i, pairwise disjoint C_i
        v
Measure.sum_i corrected_i.restrict C_i
        =
N_epsilon.restrict (⋃ i, C_i)
        |
        | MISSING: N_epsilon((⋃ i, C_i)^c) = 0
        v
N_epsilon on Set.univ
        |
        | affineNormalizeMeasure / full evidence normalization
        v
whole ambient residual posterior
```

The candidate and owned unions agree by `iUnion_pairOwnedC1Cell`; therefore
`U` may equivalently be written as the union of
`affineC1LiveCoreTubePairCandidate`.  This reindexing does not strengthen its
coverage.

The available geometric theorem has the direction

```lean
(⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) ⊆
  ⋃ t, affineC1LiveCoreTubeTripleCandidate prior hepsilon t
```

It says that the tube union contains the safe one-dimensional core.  It does
not say that the two-dimensional tube union contains all of `Plane`, all of a
canonical physical region, or almost every point for the full ambient
numerator.

## Minimal presently provable middleware

The smallest useful unconditional theorem is the restriction identity below.
It should introduce no new geometric premise.

```lean
theorem refinedOwnedCorrectedSum_eq_residualNumerator_restrict_union
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Measure.sum (fun i =>
      ((affineC1LiveCoreTubeTotalCOVData
          A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
            prior epsilon).restrict
        (affineC1LiveCoreTubeOwnedCell
          (A := A) (hnonescape := hnonescape) (hne := hne)
          prior hepsilon i)) =
      (priorMeasure.withDensity (fun z => ENNReal.ofReal
        (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z))).restrict
        (⋃ i, affineC1LiveCoreTubeOwnedCell
          (A := A) (hnonescape := hnonescape) (hne := hne)
          prior hepsilon i) := by
  -- 1. Prove the compatible-prior numerator equals
  --    `volume.withDensity (P.physicalWeight prior epsilon)`; the RHS density
  --    is independent of `P`.
  -- 2. For each `i`, use
  --    `AffineAlignedNormalTubeCOVData.correctedExplicitCellMeasure_eq_physical`.
  -- 3. Commute restriction with `withDensity` by `restrict_withDensity`.
  -- 4. Collapse `(volume.restrict P_i.cell).restrict C_i` to
  --    `volume.restrict C_i` using
  --    `affineC1LiveCoreTubeOwnedCell_subset_totalCOVData_cell`.
  -- 5. Rewrite every summand as `N_epsilon.restrict C_i`.
  -- 6. Apply `Measure.restrict_iUnion` using the registered measurability and
  --    pairwise-disjointness of the refined owned cells.
```

The exact conditional upgrade to the whole physical numerator needs only the
following support premise:

```lean
(hsupport : ∀ᵐ z ∂(
  priorMeasure.withDensity (fun z => ENNReal.ofReal
    (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z))),
  z ∈ ⋃ i, affineC1LiveCoreTubeOwnedCell
    (A := A) (hnonescape := hnonescape) (hne := hne)
    prior hepsilon i)
```

and concludes

```lean
Measure.sum (fun i => corrected_i.restrict owned_i) =
  priorMeasure.withDensity (fun z => ENNReal.ofReal
    (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z))
```

by `Measure.restrict_eq_self_of_ae_mem hsupport` and the unconditional
restriction identity.

This a.e. support statement is the minimal literal missing identity.  Since
the compatible Gaussian density and positive-noise residual likelihood are
strictly positive everywhere, it is essentially a full ambient-volume a.e.
coverage requirement for `U`.  The registered `H¹` safe-core cover does not
imply it.

## Implication for the paper route

If the paper claims an exact finite-noise whole ambient posterior, it must
prove the support premise above or enlarge the physical family until it holds.
If the intended theorem is asymptotic, exact whole-space coverage is stronger
than necessary: one may instead retain the restriction identity and prove
that the complementary full-numerator mass is negligible relative to the
full evidence.  That would be a tail/complement theorem, not an identity and
not a consequence of the current normalized refined-owned sum package.

No Lean/lake replay was run for this audit.

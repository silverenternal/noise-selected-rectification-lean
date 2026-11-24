# N1 affine canonical boundary H1-null evidence (2026-09-24)

## Scope

This is second-stage N1/G2 work only.  It does not use or count QTDS or the
previous JMAA manuscript.

## Finding

The boundary-null premise in
`N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924.lean` is
derivable for the literal affine allocation.  The canonical sources are not
arbitrary open sets:

1. `canonicalSourceOfIndex` is
   `reciprocalGridCanonicalOwnedCOVCellSource`;
2. `reciprocalGridCanonicalOwnedCOVCellSource` is the ambient metric ball
   `localCOVCellSource base (1 / (index + 1))`;
3. its radius is positive by
   `reciprocalGridCanonicalOwnedCOVCellRadius_pos` (or directly by
   `positivity`);
4. in the affine skeleton the unique stratum, hence every source base, is the
   literal horizontal zero fibre.

For fixed `k`, finite closure distribution
`Finset.closure_biUnion` shows

```text
closure (union j<k source_j) \ union j<k source_j
  subset union j<k sphere(center_j, radius_j).
```

After pullback by `affineSheetHorizontalParam`, Mathlib's
`Isometry.preimage_sphere` and `Real.sphere_eq_pair` make every term a
two-point set.  The pullback is countable and therefore has real volume zero.
The existing theorem
`volume_horizontalParam_preimage_eq_H1` transports this to ambient
`euclideanHausdorffMeasure 1`.

## Verified module

The registered file
`N1AffineCanonicalBoundaryHausdorffNull20260924.lean` contains the
minimal proposed chain:

- `nearLevelCanonicalAllocationSource_eq_ball`;
- `affineCanonicalSourceCentre_mem_zeroFibre`;
- `countable_preimage_affineCanonicalSourceSphere`;
- `euclideanHausdorffMeasure_one_affineCanonicalBoundaryRemainder`.

Root focused Lean replay passed.  Registration and aggregate replay evidence
are recorded in the execution ledger and reproducibility log.

## Measure handoff

The H1-null theorem immediately closes any measure on the zero fibre that is
absolutely continuous with respect to

```lean
(Measure.euclideanHausdorffMeasure 1 : Measure Plane).restrict
  affineSheetNSRSSkeleton.zeroFibre
```

by `Measure.AbsolutelyContinuous`.  This includes intrinsic Gaussian-weighted
zero-fibre measures defined by `withDensity`.  The currently named
`affineCorrectedExplicitCellMeasure`, however, is an ambient two-dimensional
volume-density measure on a normal tube cell; its relation to this boundary
is different and should not be claimed through H1 absolute continuity.
The live selected measure is on the selected product target, so it likewise
requires pushforward/COV transport rather than a direct H1-null statement.

There is also a caller-shape distinction.  The current
`PairSpecificAffineC1CandidateAtlas.candidate_cover` field is a setwise
equality, whereas the boundary theorem produces an almost-everywhere core
cover.  Consuming the nullity therefore requires either an a.e.-cover-aware
assembly theorem or a caller whose target is the core union together with a
proof that deleting the remainder does not change the source numerator.  In
the latter route the remainder is contained in the horizontal zero fibre,
which is null for ambient two-dimensional volume; after that source nullity,
the exact measure COV transfers nullity to the live target.

## Exact imports and reusable theorem names

- `N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924`
- `N1AffineHorizontalGaussianTransport20260924`
- `Mathlib.MeasureTheory.Order.UpperLower`
- `nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex`
- `reciprocalGridCanonicalOwnedCOVCellSource`
- `affineSheetNSRSSkeleton_zeroFibre`
- `range_affineSheetHorizontalParam_eq_zeroFibre`
- `affineSheetHorizontalParam_isometry`
- `Finset.closure_biUnion`
- `Euclidean.closure_ball`
- `Isometry.preimage_sphere`
- `Real.sphere_eq_pair`
- `Set.Countable.measure_zero`
- `volume_horizontalParam_preimage_eq_H1`

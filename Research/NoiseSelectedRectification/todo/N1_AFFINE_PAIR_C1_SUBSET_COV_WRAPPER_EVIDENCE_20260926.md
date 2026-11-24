# Pair specific C1 subset COV wrapper and type boundary (2026-09-26)

## Status

`passed_scoped`; a lossless wrapper is proved for the child independent
`HasAffineAllChildMeasurableSubsetCOV` predicate.  The requested direct target
`HasAffineAlignedMeasurableSubsetCOV` remains a typed producer boundary.

## Verified theorem

`N1AffinePairC1SubsetCOVWrapper20260926.lean` proves
`exists_affinePair_refinement_allChildMeasurableSubsetCOV`.  Given any
`AffinePairAlignedNormalTubeCell P`, Gaussian prior, and positive epsilon, the
existing theorem
`N1AffinePairC1ExactLiveCOVClosure20260924.exists_affinePair_refinement_exact_live_measureCOV`
returns a same allocation/child refined cell `Q`, its unchanged literal cell
inclusion, and the exact pushforward equality.  The wrapper applies
`hasAffineAllChildMeasurableSubsetCOV_iff_map_eq` to that equality.  No map,
cell, density, or normalizer is changed.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N1AffinePairC1SubsetCOVWrapper20260926.lean
exit code 0
#print axioms ...exists_affinePair_refinement_allChildMeasurableSubsetCOV
propext, Classical.choice, Quot.sound
```

## Exact type boundary

`PairSpecificAffineC1CandidateAtlas` is parameterized by a local predicate on
`(p : ℕ × ℕ) → Set Plane`.  The pair C1 closure supplies that predicate at a
pair cell only through
`HasAffineAllChildMeasurableSubsetCOV
 (affinePairAlignedNormalTubeCellToCOVData Q) prior epsilon`.

The global first-cell caller instead fixes
`LocalCOV p S := HasAffineAlignedMeasurableSubsetCOV (P p) prior epsilon`
for `P p : AffineAlignedFirstNormalTubeCell q`.  These are different typed
objects:

* `AffinePairAlignedNormalTubeCell` carries an external pair `p`, a
  `relativeCentre`, and an area certificate naming the external child `p.2`;
* `AffineAlignedFirstNormalTubeCell` carries only a retained allocation and an
  area certificate naming canonical child `0`;
* `AffineAlignedNormalTubeCOVData` deliberately forgets either child
  certificate, while `affinePairAlignedNormalTubeCellToCOVData` and
  `affineAlignedFirstNormalTubeCellToCOVData` map into it.

There is no converse constructor from a generic COV view or an arbitrary-child
pair certificate to `AffineAlignedFirstNormalTubeCell`: it would require a
new child-zero area certificate.  The pair relative-interior witness for
`p.2` does not imply such a certificate for child `0`.  Thus the existing
pair closure cannot be silently coerced to the first-cell
`HasAffineAlignedMeasurableSubsetCOV` predicate.

## Required next producer

Close this boundary by either:

1. changing the pair-specific atlas local predicate to
   `HasAffineAllChildMeasurableSubsetCOV` on a literal pair view (then consume
   the wrapper above), or
2. proving a genuine theorem that supplies a child-zero
   `AffineAlignedFirstNormalTubeCell` with the same literal COV data and
   measurable-subset equality for every pair owner.

Until one route is supplied, this is a conditional middleware result and does
not instantiate `PairSpecificAffineLiveAtlas` or the final global posterior.

## Label-zero bridge

The same module also proves
`exists_affinePair_refinement_alignedMeasurableSubsetCOV_of_child_zero`.
When an external pair satisfies `p.2 = 0`, its refined pair cell can be
repackaged as `AffineAlignedFirstNormalTubeCell`; the pair and first-cell COV
views are definitionally the same after forgetting the certificate, and the
existing map equality gives `HasAffineAlignedMeasurableSubsetCOV`.  This closes
the first-cell handoff only for literal label zero.  It does not extend to
arbitrary child labels.

## Core-candidate limitation

The wrapper certifies a refined literal tube cell, not the measurable core
cross-image `affineAnchoredCanonicalCoreCrossImage ... p`.  The latter is a
subset of a pair candidate in the source-cover layer, while
`HasAffineAllChildMeasurableSubsetCOV` is a predicate on a whole typed
`AffineAlignedNormalTubeCOVData` object.  No constructor currently turns an
arbitrary measurable core subset into a new COVData object, and the existing
restriction theorem returns restricted measures rather than this predicate.
Consequently `candidate_localCOV` and
`localCOV_of_measurable_subset` for the core candidate remain caller fields;
the wrapper must not be read as discharging the core-to-cell physical
identification.

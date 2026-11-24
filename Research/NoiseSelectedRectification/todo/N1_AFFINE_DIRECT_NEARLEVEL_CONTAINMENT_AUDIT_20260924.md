# N1/G2 direct near-level containment audit (2026-09-24)

## Decision

The current refined candidate squares do **not** directly produce

```lean
nearLevelCanonicalAllocatedRegion ... ⊆
  affineC1LivePhysicalCandidateUnion ...
```

The obstruction is set-theoretic and typed, rather than an unresolved COV or
`epsilon` issue.  The exact missing datum remains the pointwise producer in
`AffineC1LiveNearLevelCandidateProducer`, equivalently the displayed global
containment by
`nonempty_affineC1LiveNearLevelCandidateProducer_iff_region_subset`.

## Exact geometry currently available

1. `localCOVCellSource x r` is definitionally the ambient metric ball
   `Metric.ball x r`.
2. `nearLevelCanonicalAllocatedCell ... n` is
   `disjointifyCover nearLevelCanonicalAllocationSource n`, hence is a subset
   of its own reciprocal-grid source.  The exported theorem is
   `nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex`.
3. In the affine specialization,
   `nearLevelCanonicalAllocationSource ... n` is the literal ball at
   `affineCanonicalSourceCentre ... n` with radius
   `affineCanonicalSourceRadius ... n`.
4. An active refined C1/live candidate is an open global-coordinate square
   around its retained safe-core point.  Its strongest whole-cell
   localization is
   `active_affineC1LiveCoreTubePairCandidate_subset_localCOVCellSource`: the
   square lies in the local COV ball stored by that refined tube.
5. The refined countable family covers
   `⋃ p, affineAnchoredCanonicalCoreCrossImage ... p`, a subset of the exact
   zero fibre.  No current theorem covers an ambient near-level allocated cell
   by these squares.

The allocation source ball and candidate local-COV ball have independently
chosen centres and radii.  Even adding equality of those source balls would
not close the goal: two subsets of a common ball need not contain one
another.  The compiled theorem
`common_localCOV_source_does_not_force_allocated_subset_candidate` gives the
literal nested-ball counterexample with the same centre and source.

## Epsilon-independent refinement

Status of
`N1AffineEpsilonIndependentC1LiveCoreTubeCover20260924.lean`:
**retired_duplicate as a producer route**.  The later
`N1AffineUniformCoreTubeCompactHead20260924.lean` subsumes its geometric
content and additionally exports the open candidate union, compact-head
thickening, and ball-tube conclusions.

The former dependence of the chosen candidate square on `epsilon` is an
implementation artifact.  The registered compiled module
`N1AffineUniformCoreTubeCompactHead20260924.lean` performs

```text
raw pair tube
  → C1 refinement
  → half-radius compact sandwich
  → fixed open square and compact coordinate window
```

before introducing `epsilon`.  It proves:

- `AffineCorePointUniformLiveTube.exactLiveCOV`: the same fixed square
  has exact subsetwise live COV for every `epsilon > 0` and every compatible
  Gaussian prior;
- `exists_affineCorePointUniformLiveTube`: the full refinement keeps
  the original safe-core point as centre;
- `exists_affinePairCountableUniformLiveTubeCover`: Lindelof
  selects a countable family of these fixed squares covering the safe core,
  with universal positive-`epsilon` COV payload.

The retired duplicate has no producer interface unavailable from the uniform
module: its explicit compact-window fields correspond exactly to
`AffineCorePointUniformLiveTube.compactContainment`, and its countable-cover
`exact_live_COV` field is obtained termwise from
`AffineCorePointUniformLiveTube.exactLiveCOV`.  Its only additional theorem is
the small audit counterexample
`common_localCOV_source_does_not_force_allocated_subset_candidate`; that
lemma documents the containment obstruction but is not part of the chosen
producer route.

This removes moving radii from later limit arguments.  It does not enlarge
the covered set from the zero-fibre safe core to the promoted two-dimensional
near-level region.

## Minimal enhancement

For the already fixed candidate family, the minimal sufficient and necessary
enhancement is exactly:

```lean
candidateIndex : ∀ n,
  nearLevelCanonicalAllocatedCell ... n → ℕ × ℕ

point_mem_candidate : ∀ n z,
  (z : Plane) ∈ affineC1LiveCoreTubePairCandidate ...
    (candidateIndex n z)
```

Equivalently, a stronger but easier-to-use indexed enhancement may provide a
candidate index `i n` and a proof

```lean
nearLevelCanonicalAllocatedCell ... n ⊆
  affineC1LiveCoreTubePairCandidate ... (i n).
```

Neither follows from current source-localization fields.  A geometry producer
must construct candidates from every ambient point of every allocated cell,
or rebuild the allocation from an ambient refined-square cover before
disjointification.  Refining only at zero-fibre safe-core points cannot supply
this datum.

## Verification

Run from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineUniformCoreTubeCompactHead20260924.lean
```

The registered file compiles and its printed axioms contain only the standard
`propext`, `Classical.choice`, and `Quot.sound` dependencies.

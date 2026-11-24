# N1/G2 pair-indexed C1 cover-aware repartition blueprint (2026-09-24)

## Exact target

Produce actual cells indexed by the literal pair `p : ℕ × ℕ` such that the
same family is measurable, pairwise disjoint, covers the intended affine
physical region, stays inside a C1/local-COV candidate carrying pair `p`, and
satisfies the termwise local COV statement used by countable measure
assembly.

## Predecessor and failure gate

The predecessor is
`N1AffineCountableC1RefinementCoverObstruction20260924.lean`.  It proves that
shrinking one member of an already disjoint parent cover strictly loses
coverage.  Therefore this node must not use a family of disjoint parents
followed by proper half-radius subsets.

The failure gate is explicit: if the C1 candidates do not cover the target,
least-index ownership covers only their union.  Measurability, local C1
regularity, or parent containment cannot repair a missing point.

## Cover-aware construction

Let `candidate p` be an overlapping measurable C1 domain carrying the exact
local data for pair `p`.  Encode pairs by `Nat.pair`, apply the repository's
`disjointifyCover`, and decode back:

```text
cell p = disjointifyCover (fun n => candidate (Nat.unpair n)) (Nat.pair p.1 p.2).
```

This construction has four atomic consequences:

1. `cell p` is measurable when every `candidate p` is measurable;
2. the cells are pairwise disjoint because `Nat.pair` is injective;
3. `cell p ⊆ candidate p`;
4. `⋃ p, cell p = ⋃ p, candidate p`, hence exact target coverage follows
   from the candidate-cover hypothesis.

For a termwise predicate `LocalCOV p S`, add the exact restriction law

```text
MeasurableSet S → S ⊆ candidate p → LocalCOV p (candidate p) → LocalCOV p S.
```

It transfers the candidate theorem to the identical owned cell.  This
matches the existing generic square-COV restriction theorem and the live
measurable-subset COV interface; it does not infer a measure-level COV from a
whole-cell mass identity.

## Implemented static interface

`N1AffinePairIndexedC1CoverAwareRepartition20260924.lean` defines:

- `pairEncodedCandidate` and `pairOwnedC1Cell`;
- exact reindexing and union lemmas;
- measurability, same-pair containment, and pairwise disjointness;
- `PairIndexedC1CandidateCover`;
- `PairIndexedC1OwnedCover`;
- `PairIndexedC1CandidateCover.toOwnedCover`.

The output embeds the earlier `CountableRefinedCellCoverCertificate` and adds
`cell_subset_target` for assembly support and `termwise_localCOV` on the exact
same cells.  Measures restricted to `cell p` can therefore use these literal
cells as the disjoint support family consumed by countable COV assembly.

## Literal-object audit and earliest obstruction

Construct a concrete `PairIndexedC1CandidateCover` for the affine target.
This requires a pair-indexed replacement for the fixed `(0,0)` fields of
`AffineAlignedFirstNormalTubeCell`: same-pair centre/window, same-pair area
certificate, inverse-C1 neighbourhood, candidate measurability, and an exact
proof that the candidates cover the physical target.  The local theorem must
then be stated on arbitrary measurable subsets of each candidate, or be
shown hereditary using the existing subset-COV machinery.

The current producer cannot be generalized by replacing the printed zeros
with a pair variable. Its arbitrary-index area route requires

```text
affineCanonicalChild ... p.2 ∈
  nhdsWithin (oldAnchoredCenter p.1) zeroFibre.
```

`HasLiteralAllPairCanonicalNeighbourhood` records that premise without
renaming any object. `not_hasLiteralAllPairCanonicalNeighbourhood` proves it
is false: for fixed anchored index `0`, the premise at pairs `(0,0)` and
`(0,1)` would put the same old anchored centre in two pairwise-disjoint
canonical children. Thus the earliest missing input is already the
same-pair centre/local-incidence producer. Windows, area certificates, C1
inverse balls, candidate coverage, and subset-COV transport occur strictly
after this failed premise in the existing construction.

A viable new construction must choose a literal centre separately at a
relative-interior point of each usable cross-cell (and handle empty or
interiorless cross-cells explicitly), then
rebuild the anchored window and area data at that same pair-specific centre.
The child-boundary refinement does not do this: its centre at encoded pair
`p` is definitionally the old centre `p.1`.

Until that pair-specific-centre instance exists and is checked, this node is
an implemented generic repartition interface plus a typed earliest
obstruction, not a completed affine C1 geometry theorem.

## Promotion rule

Promotion requires a focused Lean replay of all printed endpoints,
trusted-boundary inspection, and then an affine instantiation whose candidate
cover and subset-COV fields are proved rather than postulated.

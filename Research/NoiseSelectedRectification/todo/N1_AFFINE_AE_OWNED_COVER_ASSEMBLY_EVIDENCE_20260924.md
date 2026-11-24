# N1 affine a.e.-owned cover assembly evidence (2026-09-24)

## Scope

This is second-stage N1/G2 work only. It does not use, edit, or count QTDS or
the preceding JMAA manuscript.

## Blueprint

The canonical child decomposition proved in
`N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924.lean` gives

```text
canonical child = relative-interior core ∪ boundary remainder.
```

If every boundary remainder is null for the literal source measure `μ`, the
cores cover the zero fibre only `μ`-almost everywhere. The existing exact
`PairIndexedC1CandidateCover` cannot represent that fact without asserting a
false set equality.

The minimal replacement is therefore:

1. candidate cells are measurable and pointwise contained in `target`;
2. `target` is contained in their union `μ`-almost everywhere;
3. least-index ownership disjointifies the candidates;
4. ownership preserves their union exactly;
5. consequently
   `μ.restrict target = Measure.sum (fun p => μ.restrict (ownedCell p))`.

The last identity is the literal bridge into the existing countable
piecewise-map and normalized COV theorem.

## Implemented atoms

File:
`Research/NoiseSelectedRectification/N1AffineAEOwnedCoverAssembly20260924.lean`

- `PairIndexedC1AECandidateCover`: a measure-aware candidate atlas with an
  a.e. target-cover field and hereditary local COV.
- `PairIndexedC1AEOwnedCover`: measurable pairwise-disjoint owned cells,
  target containment, a.e. coverage, and local COV on the identical cells.
- `PairIndexedC1AECandidateCover.toAEOwnedCover`: least-index ownership,
  reusing the registered `pairOwnedC1Cell` without introducing a second
  disjointification.
- `PairIndexedC1AEOwnedCover.target_ae_eq_iUnion_cell`: semantic equality of
  target and owned union for `μ`.
- `PairIndexedC1AEOwnedCover.restrict_target_eq_sum_restrict_cell`: exact
  restricted-measure decomposition via `Measure.restrict_iUnion`.
- `PairIndexedC1AEOwnedCover.piecewise_normalized_probability_COV_package`:
  thin caller for the existing countable piecewise normalized COV theorem.
- `ae_mem_iUnion_affineAnchoredCanonicalCoreCrossImage_of_boundary_null`:
  combines boundary-null core coverage with the registered exact affine
  joint-image cover to produce the required pair-indexed a.e. cover.
- `affineCoreCrossImageAECandidateCover`: concrete adapter which installs
  those core cross-images in the generic a.e.-cover interface once their
  measurability and hereditary local COV payload are supplied.

## Literal-object audit

- The owned cell is exactly `pairOwnedC1Cell candidate p`.
- The component source measure is exactly `μ.restrict (owned.cell p)`.
- The measure sum in the global caller uses those same restricted measures.
- Boundary remainders are not assigned to a chart and are not silently
  discarded setwise; their removal is justified only by the supplied
  measure-null premise.
- No claim is made that arbitrary open-source boundaries are null.

## Remaining producer boundary

For the concrete affine live posterior, a future caller must still supply:

1. nullity of every literal `affineCanonicalBoundaryRemainder` for the exact
   physical/source measure used in that caller;
2. measurable concrete core candidates and the local subset-COV theorem on
   those same candidates;
3. a positive owned component and finite total mass (or equivalent global
   hypotheses already used by the normalized COV package).

This middleware removes the false need for setwise relative-interior
coverage.  The separate registered affine boundary theorem proves the
premise for ambient `H¹`; other caller measures still require the appropriate
absolute-continuity or COV handoff.

The concrete `affineCoreCrossImageAECandidateCover` is a zero-fibre `H¹`
adapter.  Its candidates are one-dimensional core cross-images, not the
two-dimensional physical tube cells used by
`affineCorrectedExplicitCellMeasure`.  It closes an intrinsic-charge
assembly interface but does not instantiate `PairSpecificAffineLiveAtlas`
by itself.

## Verification status

Focused root replay passed with only `propext`, `Classical.choice`, and
`Quot.sound`.  The module is registered for full and trusted-boundary replay.

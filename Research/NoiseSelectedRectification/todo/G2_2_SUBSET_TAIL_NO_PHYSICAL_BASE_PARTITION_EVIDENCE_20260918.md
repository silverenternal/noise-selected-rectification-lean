# G2-2 subset tail transport without a physical-base partition (2026-09-18)

## Artifact

`P2G2NormalizedPosteriorTailFromEnvelopeSubset20260918.lean` is registered in
`lakefile.lean`.  Its theorem
`tendsto_normalized_physicalTail_mass_zero_of_smallRadius_envelope_subset`
reuses the checked cellwise Gaussian envelope and intrinsic `Gq` budget, but
replaces exact physical-tail reassembly by the weaker containment

```text
physicalTail N ⊆ ⋃ i, cell (i + N).
```

The proof compares restricted measures by `Measure.restrict_mono`, using the
explicit nonnegativity and integrability of the normalized posterior, then
applies the already checked shifted-union tail limit.  Thus no measurable
partition of a separately named physical-base space is required by this
analytic transport atom.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/P2G2NormalizedPosteriorTailFromEnvelopeSubset20260918.lean
```

passes.  The `#print axioms` report contains only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` is present.

## Boundary

This removes one unnecessary *interface* requirement, not the geometric
NSR-S gap.  A general allocation still has to prove the subset inclusion into
the shifted measurable cells, the local Gaussian-envelope bound, and posterior
nonnegativity/integrability.  Existing owner-incidence facts provide a
zero-fibre partition of the ambient allocation cells but do not imply this
tail containment or the allocated-to-tangent-image realization.  Therefore
G2-2 and G2-3 remain `in_progress`.

The canonical finite-cell specialization is now checked separately in
`G2_2CanonicalResidualTailShiftedSubset20260918.lean`: removing the first
`N` cells from `nearLevelCanonicalAllocatedRegion` gives exactly
`⋃ i, nearLevelCanonicalAllocatedCell (i + N)`.  See
`G2_2_CANONICAL_RESIDUAL_TAIL_SHIFTED_SUBSET_EVIDENCE_20260918.md`.  This
does not identify an arbitrary physical tail with that canonical residual.

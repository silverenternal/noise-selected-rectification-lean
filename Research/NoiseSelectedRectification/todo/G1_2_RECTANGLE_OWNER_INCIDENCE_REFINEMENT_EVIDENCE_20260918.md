# G1-2 rectangle owner-incidence refinement (2026-09-18)

`G1_2RectangleOwnerIncidenceRefinement20260918.lean` proves the strongest
allocation-to-incidence bridge currently available without a chart witness.
For a rectangle index `i`, the target-fibre restriction of its allocated piece
is exactly the countable union of measurable cells indexed by the canonical
allocation owner `k`:

```text
allocatedRectanglePiece i ∩ zeroFibre
  = ⋃ k, rectangleOwnerIncidenceCell i k.
```

Each owner cell is measurable, is contained in the literal stratum selected
by the canonical source owner, and the cells are pairwise disjoint in `k`.
The proof uses only the existing allocation disjointification and the proved
zero-fibre owner-incidence identity.  It does **not** prove that any owner
cell, or any whole rectangle piece, is an `actualZeroSlice` image.  In
particular it supplies no pointwise inverse-chart witness and no Hausdorff
area formula for arbitrary rectangles.

## Verification

```sh
lake env lean Research/NoiseSelectedRectification/G1_2RectangleOwnerIncidenceRefinement20260918.lean
```

The file reports only kernel axioms `propext`, `Classical.choice`, and
`Quot.sound`; it has no `sorryAx` dependency.

The theorem is registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.

## Gate disposition

This closes the countable measurable owner-refinement sub-obligation at the
zero-fibre set level.  G1-2 and G2-1 remain `in_progress`: a model-specific
allocated-to-chart pointwise image realization (or an equivalent common
window containment and purity result) is still absent.

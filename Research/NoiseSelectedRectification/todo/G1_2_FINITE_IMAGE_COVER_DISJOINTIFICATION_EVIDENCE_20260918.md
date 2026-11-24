# G1-2 finite image-cover disjointification atom (2026-09-18)

`G1_2FiniteImageCoverDisjointificationAtom20260918.lean` kernel-checks the
least-index disjointification of a countable-indexed family: the pieces are
pairwise disjoint, every point of the original union belongs to some
least-index piece, each piece remains contained in its original allocated set,
and an explicit inclusion `A i ⊆ f i '' W i` transfers to the piece.
The exact equality `⋃ i, leastPiece A i = ⋃ i, A i` is also kernel-checked.

This is a generic combinatorial bridge. It becomes useful for G1-2 only after
the geometry supplies a finite cover and one fixed-window image witness for
each allocated set. The current NSR-S API supplies neither witness family, so
G1-2 remains `in_progress`; no global reassembly claim is made.

Independent replay:

```sh
lake env lean Research/NoiseSelectedRectification/G1_2FiniteImageCoverDisjointificationAtom20260918.lean
```

The declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.

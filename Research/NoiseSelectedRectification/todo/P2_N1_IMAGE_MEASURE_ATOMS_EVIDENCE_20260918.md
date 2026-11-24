# P2/N1 image-measure atoms (2026-09-18)

Two independently checked atoms are now registered:

* `P2N1FixedSliceCompactBorelAtom.lean` proves compactness and Borel
  measurability of a continuous image of a closed finite-dimensional ball.
* `P2N1ImagePullbackMeasure.lean` defines source pullback/image measures and
  proves their evaluation on measurable cells under measurable embeddings,
  including the ambient-source restriction formula for a continuous injective
  map on a Borel Polish domain.

Both modules have no `sorryAx`; their declarations use only ordinary Lean
logical axioms. They provide measure-theoretic infrastructure for G2-1, but do
not assert an area formula or establish the missing NSR-S physical image
realization. G2-1 remains `in_progress`.

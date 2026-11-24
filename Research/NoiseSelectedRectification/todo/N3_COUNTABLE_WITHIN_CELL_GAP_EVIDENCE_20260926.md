# N3 countable within-cell gap aggregation (2026-09-26)

`N3CountableWithinCellGapAggregation20260926.lean` defines the union of the
literal N2 promoted-cell omissions over any finite-head complement. It proves
the union measurable from measurability of each image. If one common
pointwise residual-energy lower bound holds on each **within-cell** omitted
part, its actual Gaussian-likelihood integral is at most one
`exp(-delta/(2 ε²))`. The proof invokes the probability-prior energy-gap
integral theorem on the union, rather than summing infinitely many identical
per-cell exponential bounds.

This is a genuine countable reassembly adapter. It does not derive the
within-cell energy barrier, chart coverage, image measurability, evidence
floor, or the physical covered-part charge budget from F-side geometry. In
particular, the affine obstruction on `univ \ chart''cell` does not settle the
smaller `cell \ chart''cell` premise. The countable gap can be charged once
only after the common barrier is proved for the chosen allocation.

Subsequent evidence in
`N2_WITHIN_CELL_AFFINE_GAP_FIBRE_EVIDENCE_20260926.md` settles that smaller
set for the selected affine chart: conditional on the stated affine
near-level nonescape witness, some actual cell contains a zero-residual
point outside its coordinate image. Therefore this common-positive-barrier
consumer cannot be instantiated on **all** selected affine cells. The
declaration remains a valid conditional aggregation theorem for any other
genuine geometric gap satisfying its premise; it is retired from the active
affine physical transport route. The correct active domain is the image of
the coordinate set under the physical inverse chart.

Focused `lake env lean
Research/NoiseSelectedRectification/N3CountableWithinCellGapAggregation20260926.lean`
passes. Terminal `#print axioms` reports only `propext`, `Classical.choice`,
and `Quot.sound`.

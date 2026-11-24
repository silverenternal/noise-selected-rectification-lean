# N2 zero-fibre trace versus promoted physical cell

Source: `Research/NoiseSelectedRectification/N2ZeroFibreTraceCannotIdentifyPhysicalCells20260926.lean`.

The generic theorem `disjointified_trace_eq_of_source_traces_eq` proves that
indexwise equality of source traces on a fixed zero fibre survives the same
least-index disjointification. The concrete open-cover countermodel has two
source families on `ℝ` that cover all of `ℝ` and agree on the zero fibre
`{0}` at every index. Their allocated exact-fibre cells therefore agree at
every index, but their first physical cells differ at `3/2`.

Thus the N1 exact-fibre allocation and N2 near-level physical allocation
cannot be identified from shared fibre coverage, indexwise exact-fibre
traces, or equality of their ambient unions alone. A valid transfer must
prove the particular promoted cell's intersection with its selected local
inverse image and separately control the remainder. The existing
`N2PromotedCellChartOverlapCOV20260926` and
`P2N3LiteralCellLocalCOVComparison20260926` address the covered portion;
neither supplies whole-cell image coverage or an epsilon-uniform normal
majorant for the remainder.

Focused check: `lake env lean Research/NoiseSelectedRectification/N2ZeroFibreTraceCannotIdentifyPhysicalCells20260926.lean` passed. All exported axioms reported by `#print axioms` are limited to `propext`, `Classical.choice`, and `Quot.sound`.

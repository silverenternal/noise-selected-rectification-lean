# N2 compact allocation-head bridge (2026-09-25)

## Kernel-checked middleware

`N2CompactAllocationHeadMiddleware20260925.lean` proves, for the same
`CertifiedRadiusAnchoredSliceAllocation` and any finite index head:

* `isCompact_certifiedAmbientHead_of_compactCells`: a finite union of allocated
  ambient cells is compact when each selected cell is compact;
* `isClosed_zeroFibre_of_clean`: the exact zero fibre is closed under the
  existing clean residual regularity;
* `isCompact_certifiedZeroFibreHead_of_compactCells_of_isClosed`: the
  corresponding zero-fibre head is compact from compact selected cells (using
  the preceding closedness lemma);
* `certifiedAmbientAllocation_eq_head_union_tail`: the exact head/tail set
  decomposition for the allocation.

The file checks with `lake env lean` and has no `sorryAx` (only the standard
`propext`, `Classical.choice`, and `Quot.sound` dependencies).

## Exact remaining gap

`CertifiedRadiusAnchoredSliceAllocation` currently exports only
`ambient_measurable` for each `ambientCell`; it does not export
`IsCompact`, `IsClosed`, boundedness, or a common compact ambient container.
The certified tangent cells are measurable subsets of closed tangent balls,
but a measurable subset of a compact ball need not be compact.  The slice
image equality therefore does not upgrade the finite N1 head to a compact
physical head.  Likewise the existing canonical finite-source-head theorems
refer to a separate canonical-source allocation and do not identify its cells
with the N1 allocation cells.

Consequently the middleware is conditional and must not be promoted to a
small-noise theorem.  To close this bridge one must add either (a) closedness
(or compactness) of each selected ambient allocation cell, or (b) an exact
finite physical-rectangle decomposition with a controlled remainder for the
same allocation.  Neither input is currently present in the second-stage
allocation API.

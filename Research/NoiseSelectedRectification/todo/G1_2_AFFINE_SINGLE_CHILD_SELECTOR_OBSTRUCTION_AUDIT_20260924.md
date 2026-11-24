# G1-2 affine single-child selector obstruction — semantic audit (2026-09-24)

`G1_2AffineSingleChildSelectorObstruction20260924.lean` addresses precisely
the invalid inference from the current affine joint bridge to a same-child
selector.  It uses the same generic `jointCell` definition as the affine
bridge, but deliberately does not claim a model of the affine sheet.

The countermodel has one anchored image `Bool`, split into the two allocated
canonical children `{false}` and `{true}`.  Those children are pairwise
disjoint and their union is exactly the anchored image.  Nonetheless no map
`selector : ℕ → ℕ` can make the selected joint cell equal the full anchored
cell at index zero.  Hence pairwise-disjoint image reassembly, even with exact
coverage, cannot manufacture the containment required by
`HasAffineSingleCanonicalChildSelector`.

The concrete audit found no stronger producer.  The continuous affine
allocation gives actual slice-image equalities and the canonical interface
gives a labelled disjoint partition of the zero fibre.  `Unit` affine labels
and the checked label-dimension theorem do not identify the allocation index.
No theorem connects an entire actual anchored image to one literal allocated
canonical child.  The missing fact is exactly the pre-existing
`AnchoredCanonicalSliceBridge`, equivalently the selector criterion's
same-child joint-cell equality.

Accordingly this blocks only the proposed inference.  It establishes no
failure of the concrete affine allocation, no nonescape result, no charge,
coarea, tail, posterior, or parent-gate conclusion.

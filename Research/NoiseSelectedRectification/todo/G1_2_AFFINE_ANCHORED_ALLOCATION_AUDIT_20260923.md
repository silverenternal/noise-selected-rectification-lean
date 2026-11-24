# G1-2 affine anchored-allocation audit — 2026-09-23

Status: **proved for the literal zero fibre; not a physical near-level allocation**.

`G1_2AffineSheetAnchoredAllocation20260923.lean` instantiates
`ZeroFibreAnchoredSliceAllocation` for the Euclidean affine residual
`(s,v) ↦ v`.  It proves all of the following without `sorry`:

- the derived literal zero fibre is nonempty;
- the actual derivative has literal normal rank one on the ambient plane, so
  the common-normal-rank premise is discharged for the affine witness;
- there is a countable Borel pairwise-disjoint ambient allocation covering the
  literal zero fibre;
- for every cell, its `canonicalOwnedPhysicalBase` is exactly
  `actualZeroSlice '' tangentCell`.

This closes the strengthened G1-2 *slice-image* assumption for this concrete
zero-fibre witness.  The area identity remains the certified output of the
existing refined common-rank area theorem, rather than a new measure formula.

## Boundary still open

The constructed `ambientCell` is the disjointification of refined source
windows.  It has not been proved equal to any `canonicalNearLevel` allocated
cell, and it defines no epsilon-dependent normal tube.  Thus it supplies
neither an ambient posterior allocation nor a same-child normal/tangent mass
identity.  The exact unresolved bridge is an equality/inclusion relating the
literal near-level allocation restricted to the zero fibre to these anchored
cells; target containment alone does not establish it.

This limitation is consistent with the existing general obstruction in
`G1_2CommonPhysicalTubeRefinementCountermodel20260915.lean`: a local slice
realization cannot by itself determine a common physical-tube allocation.

## Exact zero-fibre reassembly update (2026-09-23)

`G1_2ZeroFibreAnchoredSliceReassembly20260923.lean` now proves, for every
`ZeroFibreAnchoredSliceAllocation`, that its Borel physical bases are pairwise
disjoint and their union is exactly the literal `zeroFibre`.  Using the
allocation's existing per-cell `slice_image_eq`, it also proves the exact
union identity for the actual-zero-slice images.

`G1_2AffineSheetAnchoredSliceReassembly20260923.lean` instantiates this to
the concrete affine sheet: there exists an anchored allocation whose
pairwise-disjoint physical bases reassemble its literal zero fibre.

This completes the reassembly portion available from the strengthened class.
It does not establish the desired A3 containment in a particular
`nearLevelCanonicalAllocatedStratumSlice`: the allocation class has no
canonical near-level allocation, label, or index field.  Hence there is no
well-typed matching child to which an inclusion can be proved.  Adding a
function `i ↦ k` and a containment premise would be a new strengthened
interface, not a consequence of the current object.  The generic
least-index interior countermodel remains applicable to any attempt to infer
such a relation from zero-fibre coverage and ambient disjointness alone.

Validation:

```sh
lake build FlowAArchitectureProofs
```

passed after registering both reassembly modules (9,739 jobs).  Their printed
axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.

## Explicit canonical-child bridge interface (2026-09-23)

`G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923.lean` introduces
`AnchoredCanonicalSliceBridge`.  It adds exactly one structural datum beyond
the anchored allocation: `canonicalIndex : ℕ → ℕ` and the literal containment
of each anchored `actualZeroSlice '' tangentCell` in the assigned
`nearLevelCanonicalAllocatedStratumSlice`.  It contains no `sliceCharge`,
prior, density lower bound, or normal-tube field.

The checked theorem `physicalBase_subset_canonicalSlice` transfers this field
to the corresponding `canonicalOwnedPhysicalBase`, using the existing exact
slice-image identity.  This isolates the interface that A3 needs before its
separate density/area-to-charge step.

No affine instantiation is claimed.  Such an instance needs an actual
`HasCanonicalNearLevelNonescape` certificate and a proved matching index for
the independently disjointified anchored cells.  The affine nonescape audit
shows the former is still blocked on uniform strict-IFT chart control; the
current anchored construction supplies neither relation.  Therefore adding a
witness here would only assume the missing theorem.

Focused source replay:

```sh
lake env lean Research/NoiseSelectedRectification/G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923.lean
```

passes with no `sorryAx` in the two exported theorem reports.

## Charge composition under the explicit bridge (2026-09-23)

`G1_2AnchoredCanonicalSliceChargeComposition20260923.lean` composes
`AnchoredCanonicalSliceBridge` with
`ennreal_mul_actualSliceArea_le_sliceCharge`.  For every anchored child it
derives `c * localArea ≤ sliceCharge ... (canonicalIndex i)` from exactly the
remaining independent inputs: a live `G_q` density floor on that actual slice,
the assigned canonical label's dimension equality, and its Hausdorff-area
identity.

Thus bridge containment is sufficient for the existing charge theorem.  No
additional geometric containment hypothesis is needed.  It does not supply
those quantitative inputs or an affine bridge witness.

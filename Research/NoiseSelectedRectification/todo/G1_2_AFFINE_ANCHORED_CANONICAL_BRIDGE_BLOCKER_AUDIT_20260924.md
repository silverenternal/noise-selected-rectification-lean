# Affine anchored-to-canonical bridge: construction audit (2026-09-24)

## Question and verdict

This audit tests whether the concrete affine
`FloorRefinedAnchoredSliceAllocation` can be supplied directly with an
`AnchoredCanonicalSliceBridge`.

**Verdict: blocked at an exact structural interface.**  No theorem currently
relates a child of the parameterized anchored allocation to one child of the
independently chosen canonical near-level allocation.  It would be unsound to
define `canonicalIndex` by choice: the required containment is not an
existential consequence of the available coverage theorems.

This is a statement about the registered interfaces, not a claim that no
future joint allocation can be constructed.

## Objects checked

The affine floor allocation is produced by

```lean
exists_affineSheet_floorRefinedAnchoredSliceAllocation
```

in `G1_2AffineSheetParameterizedFloorAllocation20260923.lean`.  Its
anchored component gives, for every `i`,

```lean
actualZeroSlice ... (A.anchored.center i) '' A.anchored.tangentCell i
  = A.anchored.ambientCell i ∩ data.zeroFibre.
```

It additionally has only the floor containment

```lean
slice image i ⊆ A.floorDomain i.
```

The bridge demanded by
`G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923.lean` has a materially
stronger field:

```lean
canonicalIndex : ℕ → ℕ
slice_image_subset : ∀ i, slice image i ⊆
  nearLevelCanonicalAllocatedStratumSlice ... (canonicalIndex i)
```

The target slices are the fixed independently selected partition

```lean
nearLevelCanonicalAllocatedCell ... k ∩
  data.stratum (nearLevelCanonicalAllocationLabel ... k).
```

They are obtained from `disjointifyCover` of a Lindelöf/choice-selected
canonical-source family, as defined in
`P2NSRSNearLevelPhysicalAllocation.lean`.  The only global result connecting
this family to the fibre is

```lean
zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice.
```

It is a countable union equality, not a per-anchored-child containment.

## Why the existing affine facts do not select an index

For the affine skeleton, the literal stratum index is `Unit`, so labels
cannot cause a mismatch.  The issue is the physical partition.  Both of the
following remain true after dropping labels:

- the anchored allocation partitions/reassembles the zero fibre through its
  own `disjointifyCover`;
- the canonical allocation partitions the same zero fibre through another
  `disjointifyCover`.

A cover or a partition equality says that every *point* of an anchored slice
belongs to some canonical child.  The bridge needs one canonical child
containing the *entire* anchored slice.  A disjoint countable partition may
split that slice across two or more children.  Neither its construction nor
any exported theorem imposes a refinement relation in either direction.

The untracked affine nonescape composition module, if its uniform-grid
premise is later discharged, only constructs
`HasCanonicalNearLevelNonescape`.  That establishes canonical-region
coverage; it does not change the definition of the canonical allocated cells
or impose this missing refinement relation.

## The viable joint-refinement blueprint

A correct replacement must construct a new allocation, rather than attach a
fictional index to the already-produced one.

For each anchored child `i` and canonical child `k`, set

```text
B(i,k) = A.anchored.ambientCell(i) ∩
         nearLevelCanonicalAllocatedCell(..., k)
T(i,k) = A.anchored.tangentCell(i) ∩
         actualZeroSlice(center(i)) ⁻¹'
           nearLevelCanonicalAllocatedStratumSlice(..., k).
```

After a fixed pairing `ℕ × ℕ ≃ ℕ`, the desired set equality is elementary:

```text
actualZeroSlice(center(i)) '' T(i,k)
 = B(i,k) ∩ zeroFibre.
```

The new child has canonical index `k`, and retains the old floor domain
`A.floorDomain(i)`.  Pairwise disjointness and zero-fibre coverage follow
from the two existing partition theorems.  This is the appropriate shape of a
future `FloorRefinedAnchoredSliceAllocation` jointly refined by canonical
cells.

## First missing Lean premise

The existing anchored structure supplies only

```lean
MeasurableSet (A.anchored.tangentCell i).
```

To populate the refined structure it also needs, for every `i,k`,

```lean
MeasurableSet
  (A.anchored.tangentCell i ∩
    (actualZeroSlice data hclean (A.anchored.center i : _) ) ⁻¹'
      nearLevelCanonicalAllocatedStratumSlice ... k).
```

No global measurability or suitably restricted continuity theorem for
`actualZeroSlice` is exported by the parameterized affine assembly.
The available actual-slice area theorem provides derivative/area facts on an
existentially selected local closed tangent ball; the allocation interface
does not retain that ball or a map-measurability certificate for each of its
returned tangent cells.  Therefore this is not derivable from the current
fields.  It is also needed before the refined allocation can preserve its
area identity, so omitting it would only move the gap downstream.

## Re-entry condition

Register a joint-refinement constructor that exports:

1. the per-`(i,k)` tangent-preimage measurability above (or a continuity-on
   certificate whose domain contains the returned tangent cell);
2. the paired ambient/tangent cells and their exact slice-image equality;
3. the inherited floor-domain containment and, if used, a countable area
   reassembly theorem.

Only then instantiate `AnchoredCanonicalSliceBridge` for the newly refined
allocation.  Do not claim a bridge for the current affine allocation or
transport its raw rectangle charge to canonical `sliceCharge`.

## Replay commands

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G1_2FloorRefinedAnchoredSliceAllocation20260923.lean
lake env lean Research/NoiseSelectedRectification/G1_2AffineSheetParameterizedFloorAllocation20260923.lean
lake env lean Research/NoiseSelectedRectification/G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923.lean
```

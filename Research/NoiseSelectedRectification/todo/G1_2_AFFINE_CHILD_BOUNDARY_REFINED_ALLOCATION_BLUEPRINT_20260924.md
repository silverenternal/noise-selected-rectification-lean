# G1-2 affine child-boundary-refined allocation blueprint (2026-09-24)

## Target

Replace the false/unsupported demand that every *old* anchored cell fit in one
canonical child by refining the actual affine anchored allocation along the
literal canonical-child boundaries.

For a pre-existing continuous floor-refined affine allocation `A`, canonical
nonescape witness, and zero-fibre nonemptiness witness, construct another
`ContinuousFloorRefinedAnchoredSliceAllocation` whose natural index decodes as
`(i,k)` and whose tangent cell is exactly

```lean
affineJointCell A (affineCanonicalChild hnonescape hne) i k.
```

The required checks are:

1. the new tangent cross-cell is Borel;
2. its actual slice image is the literal pre-existing cross-image;
3. that image is contained in literal canonical child `k`;
4. all new ambient images are globally pairwise disjoint;
5. they cover the literal zero fibre exactly once;
6. every fixed physical ambient measure has the corresponding exact `tsum`
   reassembly;
7. the old floor domain and slice continuity restrict to the new cell;
8. the refined family supplies `HasAffineSingleCanonicalChildSelector` and
   hence the existing `AnchoredCanonicalSliceBridge` interface.

## Construction

Encode `(i,k)` by `Nat.pair i k` and decode each new index with `Nat.unpair`.
Use the previously proved cross-image as the new ambient cell itself.  This is
an actual affine-family refinement: centres, actual slice maps, tangent cells,
canonical children, and all index maps are literal project objects.

## Semantic boundary

The construction does not prove that the old allocation had a selector.  It
changes the allocation by cutting each old tangent cell along all canonical
child preimages.  It also does not prove canonical nonescape; the witness
remains an explicit input.

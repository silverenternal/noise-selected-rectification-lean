# G2-2 selected-square / anchored-window criterion audit (2026-09-24)

## Object audit

The Lean artifact uses the same objects throughout:

* allocation `A` and anchored index `i`;
* centre `A.allocation.anchored.center i`;
* selected physical square centred at that point;
* `euclideanRankSelectedProductChart` and `actualZeroSlice` at that point;
* retained inverse window `W : AffineAnchoredCommonInverseWindow A i`;
* anchored `ambientCell i` and `tangentCell i`.

The coordinate step invokes the exact theorem
`euclideanRankSelectedChart_image_eq_toLp_canonicalOwnedCoordinateSubcell`.
The physical witness step invokes
`mem_canonicalOwnedBaseFootprint_iff_exists_physicalBase` with the same
canonical certificate, square, centre, `r`, and `c`.

## Minimality correction

An earlier proof draft required the whole two-dimensional selected square to
lie in `ambientCell i`.  That is stronger than the conclusion uses.  The
checked interface retains only

```text
canonicalOwnedPhysicalBase square ⊆
  canonicalOwnedPhysicalBase (ambientCell i).
```

This is the exact same-index zero-fibre condition needed after the physical
witness is recovered.

## Cover obstruction

The frozen-window side is reduced further.  If the retained window is a
neighbourhood of the base coordinate, continuity and shrinking construct a
positive selected/canonical square inside it.  The artifact also verifies
this premise automatically when the window is a positive closed ball, which
is the shape produced by the fixed-source theorem.  The current anchored
allocation still has to retain that window witness.

The anchored allocation covers the zero fibre by a union of labelled cells.
Pointwise cover membership may choose a different label for each point and
does not prove containment of a whole selected physical base in one fixed
`i`.  Likewise, a common inverse window for a fixed centre is not retained by
the present allocation constructor.  These are genuine retention obligations,
not consequences of the existing cover API.

Accordingly this artifact proves a typed criterion and its consequences.  It
does not claim that the current global anchored allocation automatically
satisfies that criterion, does not select a canonical child, and does not
prove an area or charge estimate.

# N1 countable all-pair C1 aligned refinement blueprint (2026-09-24)

## Requested target

Construct a countable family of literal pair-indexed C1 aligned live cells
which is measurable, pairwise disjoint, covers the intended all-pair physical
region, and supports the already proved local live probability-COV theorem on
each identical cell.

## Existing atoms

- Child-boundary refinement provides an exact natural encoding of `(i,k)`,
  measurable pairwise-disjoint zero-fibre images, and exact zero-fibre cover.
- Fibrewise disjointification provides measurable pair-indexed physical
  owners and pairwise disjointness by subtracting overlaps only in the tangent
  coordinate.
- Same-pair containment places these fibrewise owners inside pair-indexed
  positive parent squares, conditional on a positive common normal radius.
- `exists_c1_refinement` and the half-radius compact sandwich refine one
  `AffineAlignedFirstNormalTubeCell` to a smaller C1 cell.

## Typed mismatch

`AffineAlignedFirstNormalTubeCell` stores window and area certificates at
allocation index `0` and canonical child `(0,0)`.  The all-pair parent family
is presently only a function `(ℕ × ℕ) → Set Plane`.  There is no producer of
a pair-indexed analogue carrying, for each `p = (i,k)`, the same-index local
COV window, same-cross-image area certificate, and inverse-C1 ball.

Consequently the single-cell C1 constructor cannot be mapped over the current
all-pair family without first adding a pair-indexed local certificate type.

## Cover obstruction

Even assuming those local packages existed, pointwise shrinking preserves
measurability and pairwise disjointness but supplies only

```text
⋃ p, refined p ⊆ ⋃ p, parent p.
```

Every positive affine coordinate square contains points outside its
concentric half-radius square.  If the parents are pairwise disjoint, a point
deleted from parent `p` cannot occur in a refinement contained in another
parent.  Hence half-radius refinement cannot preserve the parent union.

## Minimal next interface

Two new pieces of data are required:

1. a pair-indexed local C1/live certificate generalising the fixed `(0,0)`
   structures;
2. `CountableRefinedCellCoverCertificate`, containing refined measurability,
   pairwise disjointness, same-parent containment, and the exact refined-cover
   equality.

The cover field must come from a cover-aware construction such as refining
the ownership partition after choosing local C1 neighbourhoods.  Independent
half-radius shrinking cannot prove it.

# N1 countable all-pair C1 aligned refinement semantic audit (2026-09-24)

## Index audit

The child-boundary index decodes `n` as `Nat.unpair n = (i,k)`.  Its exact
cross-images remain measurable, disjoint and covering.  By contrast,
`AffineAlignedFirstNormalTubeCell` refers literally to `R.A ... center 0`,
`commonInverseWindow 0`, and area-certificate indices `0 0`.  Reinterpreting
that structure as a certificate for arbitrary `(i,k)` would change the centre,
window and canonical child and is therefore inadmissible.

## Cell audit

Fibrewise disjointified physical owners are pullbacks of a common normal
window times disjoint tangent bases.  They are generally not affine squares.
The existing C1 refinement theorem returns a concentric affine square inside
one square parent; it does not return the fibrewise owner and does not prove
that the owner lies in its inverse-C1 ball.

## Preservation audit

- Measurability: available for every new affine square and every fibrewise
  owner.
- Disjointness: inherited under set inclusion from a disjoint parent family.
- Cover: not inherited under inclusion.  The static obstruction gives an
  explicit point in a positive affine square that its half-radius square
  omits, and a generic theorem shows that a missing point in one disjoint
  parent cannot be recovered by other parent-contained refinements.

Thus no current theorem yields the requested all-pair refined cover.  This is
an exact assembly obstruction, separate from local C1 regularity.

## Claim boundary

The obstruction does not say that a countable C1 live atlas is mathematically
impossible.  It rules out deriving exact cover from the current independent
same-centre shrink operation.  A cover-aware repartition or subordinate
locally finite refinement may supply the missing data later.

Verification status: `passed_scoped; registered`.  Root focused replay passed
for all five printed endpoints.  The registered build completed with 10,016
jobs, and the transitive trusted boundary checked 16,521 declarations.
Reported dependencies are either empty or restricted to `propext`,
`Classical.choice`, and `Quot.sound`.

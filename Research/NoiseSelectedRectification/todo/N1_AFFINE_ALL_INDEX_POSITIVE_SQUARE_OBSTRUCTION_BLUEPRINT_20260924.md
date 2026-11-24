# N1 affine all-index positive-square obstruction blueprint (2026-09-24)

## Target

Test the literal attempted producer obtained by assigning to every encoded
child-boundary index `n = Nat.pair i k` a positive-radius physical cell

```lean
affineSquareAmbientPullback
  (affineSheetGlobalProductCoordinate
    ((affineChildBoundaryRefinedAllocation A hnonescape hne)
      .allocation.anchored.center n))
  (radius n).
```

The needed one-time ambient consumer requires this family to be pairwise
disjoint.  Prove or refute that exact obligation before attempting an
all-index local COV package.

## Atomic proof

1. Prove that the literal centre belongs to its affine coordinate square for
   every positive radius.
2. Fix an old anchored index `i` and compare the two distinct encoded indices
   `Nat.pair i 0` and `Nat.pair i 1`.
3. Unfold only the centre field of the child-boundary refinement.  Both
   decoded indices have the same old centre `A...center i`.
4. The shared centre lies in both positive squares, contradicting pairwise
   disjointness.

## Minimal safe clipping middleware

Define the exact clipped family as the intersection of each attempted square
with its literal `affineChildBoundaryImage`.  Prove Borel measurability,
pairwise disjointness, and containment in both the square and the same-index
cross-image.  This is the smallest typed family that respects the established
one-time source partition.

## Falsification and retirement boundary

The obstruction concerns only the current positive-radius square shape at
the repeated refined centres.  It does not rule out a new positive-thickness
physical allocation with an independent disjoint owner rule.  The safe
clipping family is zero-fibre/cross-image middleware; it is not a physical
normal tube and cannot by itself carry positive ambient volume.  Therefore it
does not instantiate the normal-tube COV or prove a global posterior bound.

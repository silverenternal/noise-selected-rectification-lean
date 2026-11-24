# G2 actual physical-to-slice charge prelude

## Scope

Establish a real, local mass-to-intrinsic-charge inequality on one physical
rectangle returned by the F-derived clean-stratum construction.  The charge is
the literal Hausdorff integral of `actualLiveSliceWeight` over its actual zero
slice, and the mass is the literal prior likelihood integral over the same
ambient rectangle.

## Claim

For every literal stratum point, there is a positive-radius rectangle with a
strictly positive finite slice charge such that, for all sufficiently small
positive noise levels, its physical mass divided by the normal-rank power is
at most `2 * (2*pi)^(rank/2)` times that charge.

This is derived by applying the already-proved exact local intrinsic limit to
the constant test and taking an eventually valid upper neighbourhood of its
positive limit.  It adds no nonescape, atlas, coarea, budget, or posterior
assumption.

## Boundary

The returned rectangle is an F-derived inverse-chart image.  It is not one of
the `nearLevelCanonicalAllocatedCell` differences.  Thus it does **not**
prove the missing countable physical charge redistribution: an allocated cell
can have positive ambient volume and empty allocated zero slice, as certified
by `P2NSRSEmptySliceDomination`.  A global bridge must refine/reassign cells
through these local rectangles while preserving summable intrinsic charge.

## Acceptance

Compile the new Lean atom directly, save its output, inspect its axiom print,
and report the exact local scope and the still-open global transfer.

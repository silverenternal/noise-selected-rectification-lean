# N1 affine setwise relative-interior core cover obstruction evidence (2026-09-24)

## Scope

This node belongs only to the second-stage N1/G2 programme.  It does not use
or assess QTDS or the preceding JMAA work.

## Literal audit

The current `AffineAlignedFirstNormalTubeCell` is a positive-radius square in
the explicit global affine coordinate, but its stored area certificate is
hard-coded to canonical child `0`.  The pair-specific localization theorem
can instead produce a retained square and area certificate for an arbitrary
literal child `p.2`; that output has not yet been generalized into the
aligned-cell structure consumed by the global live posterior.

The first-cell construction supplies one unconditional coherent component:
`(0,0)`.  Repeating that fact does not construct a shared allocation with a
relative-interior centre for every nonempty pair, nor does it identify the
least-index owned candidates with an arbitrary pre-existing family `P`.

## Exact setwise obstruction

`N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924.lean` records the
earliest obstruction to the most direct producer attempt.

* Every safe core is contained in its literal canonical child.
* Literal canonical children are pairwise disjoint.
* A point in the boundary remainder of child `k` is not in core `k`.
* Hence it cannot lie in any other core either.

Thus, if one literal boundary remainder is nonempty, the union of the safe
relative-interior cores is strictly smaller than the zero fibre.  The same is
true for every pair-indexed candidate family which is termwise contained in
the core named by its second index.  Adding the old-row index cannot restore
the missing point.

This is a conditional obstruction: the current library has not proved that a
boundary remainder is nonempty for the concrete affine allocation.  It has
also not proved all remainders empty or null.  The theorem identifies exactly
which fact decides the setwise route.

## Minimal viable middleware

The shortest literal route is measure-specific:

1. prove every `affineCanonicalBoundaryRemainder ... k` is null for the exact
   corrected/live source measure;
2. replace exact candidate coverage in the final caller by coverage modulo a
   null set, or restrict all global sums and maps to the union of safe cores;
3. show the omitted boundary contributes the zero measure before probability
   normalization and piecewise-map COV assembly.

If exact setwise coverage remains mandatory, the canonical allocation must be
changed or a new local COV theorem must handle boundary pieces without a
relative-neighbourhood centre.  The explicit global coordinate alone does not
supply either statement, because the selected-source bridge is independent.

The draft also introduces the minimal all-child local object
`AffinePairAlignedNormalTubeCell`.  It retains the shared-allocation
relative-interior witness, the rebuilt local allocation, and an
`AffineSameCrossImageAreaCertificate ... 0 p.2`.  The theorem
`AffinePairRelativeInteriorCentre.exists_pairAlignedNormalTubeCell` packages
the already-proved pair-specific localization result into this type.  A later
consumer must generalize the present child-zero live-COV interface to this
object.  This removes the current child-index erasure but does not by itself
solve boundary coverage.

## Verification status

Focused root replay passed with only `propext`, `Classical.choice`, and
`Quot.sound`.  The module is registered for full and trusted-boundary replay.

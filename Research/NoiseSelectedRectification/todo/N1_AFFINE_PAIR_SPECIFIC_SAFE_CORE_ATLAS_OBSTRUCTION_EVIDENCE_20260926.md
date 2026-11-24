# N1 affine safe-core atlas obstruction (2026-09-26)

## Verified Lean artifact

`N1AffinePairSpecificSafeCoreAtlasObstruction20260926.lean` compiles with

```text
lake env lean Research/NoiseSelectedRectification/N1AffinePairSpecificSafeCoreAtlasObstruction20260926.lean
```

The theorem
`no_safeCore_pairSpecificAtlas_target_zeroFibre` proves the following.  Fix
an affine allocation, a nonempty zero fibre, and any predicate `LocalCOV`.  If
every pair candidate is contained in the literal
`affineAnchoredCanonicalCoreCrossImage` for that pair, then a nonempty
`affineCanonicalBoundaryRemainder` makes it impossible for the candidate
union to equal the whole zero fibre.  The proof uses the exact
`candidate_cover` field of `PairSpecificAffineC1CandidateAtlas` and the
already verified pairwise disjointness of canonical children.

The Lean declaration has only the standard foundations (`propext`, choice,
quotient soundness) in its printed axiom list; it does not introduce a
research `sorry`.

## Consequence for the current producer boundary

The theorem rules out the tempting implementation in which the pair atlas
sets are simply the safe relative-interior core cross-images.  Such a choice
cannot supply the setwise target equality required by the current
`PairSpecificAffineLiveAtlas` caller whenever one boundary remainder is
nonempty.  This is independent of the local COV payload: adding a
`candidate_localCOV` proof cannot repair the missing boundary points.

The result does not prove that a boundary remainder is nonempty in the affine
instance, and it does not rule out an a.e. atlas, a boundary-null theorem, or
a redesigned allocation.  It therefore records a precise conditional
obstruction rather than marking the global pair-specific atlas as proved.


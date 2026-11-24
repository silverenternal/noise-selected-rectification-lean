# N1/G2 pair-specific centre audit

## Existing facts

- `zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice` gives the
  literal zero-fibre partition by canonical children.
- `iUnion_affineJointCell_canonicalChildren_eq_tangentCell` gives, for each
  old anchored row, the exact cross-cell reassembly over all child indices.
- Only child zero currently has a proved relative-interior point:
  `affineCanonicalChild_zero_mem_nhdsWithin_firstBase`.
- `not_hasLiteralAllPairCanonicalNeighbourhood` rules out retaining one old
  row centre for every child index.

## Earliest obstruction

For an effective pair `(i,k)`, nonemptiness of the old anchored slice image
intersected with canonical child `k` chooses a point in the intersection.  It
does not prove that child `k` is a relative zero-fibre neighbourhood of that
point.  The Lean theorem
`nonempty_crossImage_does_not_imply_relativeInterior` records the minimal
counterexample: `{0}` is nonempty in `ℝ`, but is not a neighbourhood of its
only point relative to `univ`.

Thus the first missing affine fact is a relative-interior cover, not another
choice function.  Empty pairs and boundary-only pairs must contribute the
empty candidate.

## Static implementation

`AffinePairRelativeInteriorCentre A hnonescape hne (i,k)` stores a point in
the literal old row image and the neighbourhood statement for literal child
`k`.  The effective index subtype requires `Nonempty` of this structure.
From such a witness,
`exists_pairSpecific_localIncidence` rebuilds a retained allocation around
that point and invokes the existing localization theorem with child index
`k`; its output area certificate is `(0,k)`, not `(0,0)`.

`PairSpecificAffineC1CandidateAtlas` isolates the remaining global datum.  It
requires measurable C1 candidates, empty candidates for inactive pairs,
hereditary local COV, and exact target coverage.  Its `toOwnedCover` method
feeds the already proved least-index disjointification, producing the
concrete pair-indexed owned cover without reusing the old-centre all-pair
premise.

No Lean or lake command was run for this audit, by instruction.

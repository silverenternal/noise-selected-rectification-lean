# N1 selected-subset coordinate identity evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/N1AffineSelectedSubsetCoordinateIdentity20260924.lean`

## Static endpoints

- `affineAlignedPhysicalSubset_subset_cell`;
- `measurableSet_affineAlignedPhysicalSubset`;
- `affineAlignedPhysicalSubset_inherits`;
- `canonicalOwnedCoordinateSubcell_affineAlignedPhysicalSubset`.

## Status

Root focused replay accepted the first endpoints and exposed one rewrite
failure in the final coordinate identity: sequential rewriting unfolded the
affine skeleton enough to create an `hclean` transparency mismatch.  The proof
was then changed statically to keep both canonical-image equalities as typed
`have` facts and compose them in a `calc`, with the image/intersection identity
proved separately by explicit witnesses.  No theorem statement changed.

Root focused replay of the repaired module passed for all three printed
endpoints.  Their axiom dependencies were exactly:

```text
propext
Classical.choice
Quot.sound
```

At that checkpoint the status was `focused passed; pending registration and
full replay`; the registered status is recorded below.
`git diff --check` passes.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_scoped; registered`.

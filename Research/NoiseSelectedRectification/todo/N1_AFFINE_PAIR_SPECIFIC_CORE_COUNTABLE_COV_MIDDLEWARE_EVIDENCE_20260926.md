# N1 pair-specific core countable COV middleware (2026-09-26)

## Scope

`N1AffinePairSpecificCoreCountableCOVMiddleware20260926.lean` exposes the
already-constructed refine-before-Lindelöf family as a consumer-facing
certificate for one nonempty pair-specific core.

## Verified theorem

`exists_affinePair_core_countable_allChildCOV_certificate` returns a sequence
of literal `AffinePairAlignedNormalTubeCell`s such that:

- every selected tube centre lies in the same literal core cross-image;
- the core cross-image is covered by the union of those tubes;
- every tube carries `HasAffineAllChildMeasurableSubsetCOV` on its unchanged
  child-independent COV view.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N1AffinePairSpecificCoreCountableCOVMiddleware20260926.lean
```

The theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

The same module now also exports
`coreCrossImage_eq_iUnion_of_tube_subset`.  Given the existing forward cover
and the explicit caller premise that every selected tube is contained in the
relative-interior core, it proves literal equality of the core with the tube
union.  This isolates the exact missing geometric implication; it does not
derive that implication from centre membership or from the all-child COV
certificate.

## Boundary retained

This is countable-cover middleware. It does not prove that the core itself is
one COV cell, does not provide hereditary local COV for arbitrary measurable
core subsets, and does not identify the core with a corrected two-dimensional
physical cell. Those remain the active N1/N2 producer boundary.

The same module also proves
`iUnion_coreCrossImage_subset_iUnion_affineC1LiveOwnedCell`: the union of all
pair-specific cores is contained in the least-index owned-cell union of the
refined family. This is a setwise coverage bridge; it does not assert that the
owned union exhausts the full two-dimensional physical numerator.

Finally, `affinePairSpecificCore_ownedCell_cover_package` packages the owned
family's measurability, pairwise disjointness, and core-union inclusion in one
setwise interface. It remains a coverage/reassembly middleware theorem; it
contains no claim of full physical numerator exhaustion or small-noise limit.

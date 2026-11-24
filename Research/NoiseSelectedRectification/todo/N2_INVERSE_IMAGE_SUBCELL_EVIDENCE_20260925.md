# N2 inverse-image subcell middleware (2026-09-25)

`P2NSRSInverseImageSubcell20260925.lean` proves
`Xi '' (chart '' cell) = cell` for an `OpenPartialHomeomorph` chart when
`cell ⊆ chart.source` and the caller supplies inverse agreement
`Xi q = chart.symm q` on `chart '' cell`.

This supplies a usable source-subcell image realization for the N2 remainder/
refinement route. The proof is kernel-checked with only `propext` and
`Quot.sound` in its transitive axiom report. It does not identify a
canonically disjointified near-level allocation cell with a chart image: that
would still require the missing cellwise inverse-agreement and image-shape
hypotheses recorded in `P2_PROMOTED_ALLOCATION_COV_IMAGE_OBSTRUCTION_20260925.md`.

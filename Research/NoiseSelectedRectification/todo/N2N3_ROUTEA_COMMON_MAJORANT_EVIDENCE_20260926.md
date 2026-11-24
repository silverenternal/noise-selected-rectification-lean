# Route-A common-majorant allocation evidence (2026-09-26)

## Artifact

`N2N3RouteACommonMajorant20260926.lean`, theorem
`VPSP.N2N3RouteACommonMajorant20260926.exists_finset_uniform_physical_triple_tail_lt_of_common_majorant`.

## Certified statement

For a countable family of source cells and measurable embeddings `f i`, assume
one finite source budget `∑' i, ∫⁻ majorant i dμ|cell i`, a finite common
constant `C`, measurable parameter-dependent target measures `ν a i` with the
explicit certificate `ν a i ≤ C • Measure.map (f i) μ`, and three measurable
target families whose pullbacks are a.e. bounded by the source majorant.
Then one finite index head controls, uniformly in `a`, the sum of all three
physical target integrals on the literal embedded images `f i '' E a i`.

The proof scales the source envelope to `C * majorant`, applies the existing
three-family shared-tail consumer, and uses the image integral domination
certificate cell by cell. This is a genuine Route-A allocation common-
majorant bridge.

## Scope boundary

The theorem retains all transport, measurability, and finite-budget hypotheses
as caller data. It does not identify a Hausdorff/coarea measure, construct an
NSR physical allocation, or close the generic N6 theorem.

## Verification

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N2N3RouteACommonMajorant20260926.lean
```

Passed with only trusted axioms `propext`, `Classical.choice`, and
`Quot.sound`.

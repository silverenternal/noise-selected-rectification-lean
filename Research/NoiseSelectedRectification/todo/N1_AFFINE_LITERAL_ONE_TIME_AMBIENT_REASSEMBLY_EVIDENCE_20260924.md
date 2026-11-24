# N1 affine literal one-time ambient reassembly evidence — 2026-09-24

Status: global reassembly and local sharper handoff both passed focused replay.

Artifacts:

- `Research/NoiseSelectedRectification/G2_2AffineAlignedGaussianSameCrossImage20260924.lean`
- `Research/NoiseSelectedRectification/N1AffineLiteralOneTimeAmbientReassembly20260924.lean`

The main theorem aggregates exact `(i,k)` local weighted-image bounds over a
measurable pairwise-disjoint ambient family and bounds the result by one
intrinsic measure of the literal affine zero fibre. The finite corollary keeps
finiteness of the uniform normal constant and intrinsic measure explicit.

This evidence does not claim that the current `(0,0)` compact-sandwich cell
supplies the indexed family premises. See the semantic audit for the exact
missing producer fields.

The companion local theorem retains the exact weighted `(0,0)` cross-image
through the aligned physical inverse-COV and cylinder estimate.  Its explicit
measure arguments use the same normal and tangent Haar volumes as the literal
frozen-Haar product COV.

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineLiteralOneTimeAmbientReassembly20260924.lean
```

Result: exit code `0`. Both exported theorems report only the project-standard
axioms `propext`, `Classical.choice`, and `Quot.sound`.

Companion focused command:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineAlignedGaussianSameCrossImage20260924.lean
```

Result: exit code `0`; the exported theorem reports only `propext`,
`Classical.choice`, and `Quot.sound`.

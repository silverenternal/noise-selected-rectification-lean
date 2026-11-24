# N1/G2 pair-indexed C1 cover-aware repartition evidence (2026-09-24)

Artifact:
`Research/NoiseSelectedRectification/N1AffinePairIndexedC1CoverAwareRepartition20260924.lean`

Static endpoints:

- `iUnion_pairOwnedC1Cell`;
- `PairIndexedC1CandidateCover.toOwnedCover`;
- `not_hasLiteralAllPairCanonicalNeighbourhood`.

The construction uses the existing literal `disjointifyCover`.  Its output
contains a `CountableRefinedCellCoverCertificate` with measurable cells,
pairwise disjointness, same-pair candidate containment, and exact target
coverage.  The output exposes each cell's containment in the target for use
as a literal assembly support, and carries `termwise_localCOV` on those
identical owned cells, obtained only through an explicit measurable-subset
restriction field.

Status: `passed_scoped; registered`.  The focused Lean check completed with
exit code zero.
All three replayed endpoints use only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` or project axiom appeared.

Suggested focused verification from the repository root:

```bash
lake env lean Research/NoiseSelectedRectification/N1AffinePairIndexedC1CoverAwareRepartition20260924.lean
```

The registered `FlowAArchitectureProofs` build completed with 10,019 jobs.
The trusted source check passed, and the transitive trusted boundary checked
16,634 VPSP declarations with only the same three standard foundations.

The literal-object audit reaches an earlier exact obstruction before an
affine `PairIndexedC1CandidateCover` can be constructed from the current
objects. The existing arbitrary-index selected-square/area producer needs
canonical child `p.2` to be a relative zero-fibre neighbourhood of the old
anchored centre `p.1`. This cannot hold for every pair: `(0,0)` and `(0,1)`
would place the same centre in two pairwise-disjoint canonical children.
The theorem `not_hasLiteralAllPairCanonicalNeighbourhood` formalizes this
failure without relabelling the fixed `(0,0)` cell.

Therefore the unresolved mathematical input is a genuinely pair-specific
relative-interior centre/local-incidence producer, followed by windows, area certificates, C1
inverse balls, exact candidate coverage, and hereditary subset COV on those
same literal objects. The existing child-boundary refinement retains the old
centre and cannot supply that input.

The obstruction endpoint added in the second-stage audit passed root focused
replay with the same three standard foundations and no `sorryAx`.

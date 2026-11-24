# N1/G2 uniform core tube and compact-head thickness evidence (2026-09-24)

## Disposition

**Passed locally, with the whole-head containment edge still open.**

Two independent Lean modules now separate the geometric and topological
content.

1. `N1AffineUniformCoreTubeCompactHead20260924.lean` chooses the C1 refinement
   and compact chart sandwich before any prior or positive noise scale.  It
   proves that the same tube has exact live COV for every compatible prior and
   every `epsilon > 0`, and extracts an epsilon-independent countable open
   cover of each safe core.
2. `N1AffineCandidateUnionCompactHeadThickness20260924.lean` works with the
   already existing literal `affineC1LivePhysicalCandidateUnion`.  For every
   compact `head` literally contained in that union it proves:
   * a finite subcover by refined pair candidates;
   * existence of `delta > 0` with
     `Metric.thickening delta head ⊆ candidateUnion`;
   * the equivalent common-radius ambient ball tube at every head point.

The bounded horizontal zero-fibre head
`affineSheetHorizontalParam '' Icc (-R) R` is separately proved compact.

## Kernel checks from the repository root

```text
lake env lean Research/NoiseSelectedRectification/N1AffineUniformCoreTubeCompactHead20260924.lean
lake env lean Research/NoiseSelectedRectification/N1AffineCandidateUnionCompactHeadThickness20260924.lean
```

Both commands exit successfully.  The in-file `#print axioms` checks report
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears.
The new modules are intentionally not added to `lakefile.lean` or the trusted
boundary.

(`lake build Research.NoiseSelectedRectification.<module>` is not an available
target in the current Lake configuration, so the reproducible focused check
is `lake env lean` launched from the repository root.)

## Semantic audit and remaining edge

The theorem does **not** claim that the complete closed horizontal segment is
contained in the refined candidate union.  Existing safe cores are relative
interiors and cover the zero fibre only `H¹`-almost everywhere; allocation
boundary points can be omitted.  Compactness cannot repair this missing
setwise premise.

Consequently, the exact valid route is either:

* supply a separate proof that the chosen compact head is literally contained
  in the candidate union, then apply the new thickness theorem; or
* use inner regularity of the limiting tangent Gaussian restricted to
  `candidateUnion ∩ zeroFibre` to choose a large-mass compact subset, then
  apply the theorem to that subset.

Without one of these edges, a positive-thickness tube around the entire
closed tangent head remains unproved.  This is the falsification condition
recorded in the blueprint and is not promoted as a completed global N1
coverage statement.


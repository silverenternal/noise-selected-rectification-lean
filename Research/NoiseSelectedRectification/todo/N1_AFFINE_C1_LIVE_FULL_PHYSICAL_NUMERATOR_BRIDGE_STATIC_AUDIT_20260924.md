# N1 affine C1/live full physical numerator bridge — static audit (2026-09-24)

## Literal object located

The second-stage N1/G2 files had no separately named complete ambient
physical numerator measure. Every `AffineAlignedNormalTubeCOVData` uses the
same view-independent density

```text
ENNReal.ofReal ((prior.normalizingConstant * gaussianWeight z) *
  residualGaussianLikelihood epsilon z)
```

against ambient two-dimensional volume, restricted to that view's cell.
The new module names the unrestricted measure
`affineCompletePhysicalNumeratorMeasure`.

## Strongest unconditional bridge

`affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion`
identifies the exact source sum used by the new global caller with the
complete physical numerator restricted to the literal union of the same
refined C1/live candidates.

This uses:

- literal cell numerator = complete numerator restricted to the cell;
- owned cell subset of that same cell;
- pairwise disjoint least-index ownership;
- exact preservation of the candidate union by ownership.

## Coverage and boundary

`iUnion_coreCrossImage_subset_affineC1LivePhysicalCandidateUnion` proves the
existing setwise safe-core coverage on the exact new pair family.

This does not imply full ambient numerator coverage. The safe cores lie in
the one-dimensional zero fibre, while the complete physical numerator is a
density against two-dimensional ambient volume.

The exact missing producer is therefore:

```text
∀ᵐ z ∂affineCompletePhysicalNumeratorMeasure prior epsilon,
  z ∈ affineC1LivePhysicalCandidateUnion prior hepsilon
```

Under this premise, `...eq_complete_of_ae_cover` gives full equality. If the
complement has positive complete-numerator mass, `...ne_complete_of_compl_pos`
proves equality impossible.

The literal Bayesian numerator
`priorMeasure.withDensity (ofReal residualGaussianLikelihood)` is also proved
equal to `affineCompletePhysicalNumeratorMeasure` under the exact registered
Gaussian-prior compatibility hypothesis.  The restricted numerator is fed
back into the full normalized piecewise pushforward package, so the source
probability in that theorem is now the named Bayesian numerator restricted to
the candidate union.

The earlier global caller projected the generic five-part package down to its
two probability fields.  The registered declarations
`affineC1LiveCoreTube_ownedRestriction_global_COV_package` and
`..._package_without_hpos` now retain both mutual-singularity fields and the
exact normalized piecewise-map pushforward.  The bridge theorem
`affineC1Live_restrictedPhysicalNumerator_probability_COV` rewrites that
source to the named common physical numerator on the candidate union.

## Evidence status

Root focused-replayed the strengthened chain on 2026-09-24.  The registered
bridge target completed 9,032 jobs successfully;
all printed declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`.  Aggregate `FlowAArchitectureProofs` replay then passed with
10,042 jobs; the transitive trusted boundary checked 17,245 VPSP declarations,
and source scanning found no `sorry`, custom axiom, or opaque declaration.
Coverage is 565 cited / 1,392 closure / 0 missing / 0 uncovered in
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_full_physical_numerator_bridge.json`
(SHA-256
`b647dd60ddb1c1f658e8fc3366f078e45bda0cbfaabdee7f275480e01e7037bf`).
No old pre-refinement triple family is used.  Status: `passed`.

# N1/G2 actual global live-posterior composition evidence (2026-09-24)

## Scope

`N1AffineGlobalLivePosteriorComposition20260924.lean` is the closest current
actual global caller.  It uses the literal corrected physical measures, the
literal live selected measures, their cell-dependent selected coordinates,
and the dependent-Sigma target.  This record makes no preceding-stage
JMAA/QTDS claim.

## Closed inputs

The composition closes, rather than re-assumes:

- exact cover and pairwise source disjointness from
  `PairSpecificAffineC1CandidateAtlas.toOwnedCover`;
- source support directly from the restricted corrected-measure definition;
- termwise map COV from the atlas subset-COV payload;
- finite corrected total mass from the registered Gaussian live-tail theorem
  and termwise corrected/live total-mass equality;
- common target measurability, target support and target disjointness from the
  dependent-Sigma module;
- the global measurable map, summed COV, both probability certificates and
  normalized pushforward from the piecewise COV assembly.

The fallback map is a canonical measurable constant and is instantiated in
the file.

## Remaining producer boundary

Only `PairSpecificAffineLiveAtlas` remains uninstantiated.  Its substantive
geometric field says that least-index owners of the pair-specific candidate
cover are exactly the aligned live cells.  It also carries one positive member
of that identical family.  These are precisely the items not supplied by the
registered middleware; the theorem does not claim their construction.

## Verification status

`passed; registered; conditional on PairSpecificAffineLiveAtlas`.

Focused Lean replay passed with only `propext`, `Classical.choice`, and
`Quot.sound`.  The module is registered in both `FlowAArchitectureProofs` and
the transitive trusted-boundary audit.  The global replay and exact snapshot
are recorded in `G0_reproducibility_log.md`.

## 2026-09-26 producer-boundary refinement

`N1AffinePairSpecificCoreMeasurability20260926` discharges candidate
measurability for the literal relative-interior core cross-images and removes
inactive pair cores exactly.  Its a.e. candidate-cover adapter retains the
actual unresolved inputs: source-measure boundary-nullity, same-core local COV
and hereditary-subset payload, and identification with the two-dimensional
corrected physical cells.  The exact `PairSpecificAffineLiveAtlas` remains
unconstructed.

The H¹-specific adapter now discharges the boundary-null premise using the
registered `euclideanHausdorffMeasure_one_affineCanonicalBoundaryRemainder`
 theorem. The exact global atlas is still conditional on same-core local COV
and literal two-dimensional corrected-cell identification.

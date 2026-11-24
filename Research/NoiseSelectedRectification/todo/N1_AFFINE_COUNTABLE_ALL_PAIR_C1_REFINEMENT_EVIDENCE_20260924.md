# N1 countable all-pair C1 aligned refinement evidence (2026-09-24)

Artifact:
`Research/NoiseSelectedRectification/N1AffineCountableC1RefinementCoverObstruction20260924.lean`

Static endpoints:

- `pairwiseDisjoint_refined_of_subset`;
- `iUnion_refined_subset_iUnion_parent`;
- `iUnion_refined_ne_iUnion_parent_of_missing`;
- `exists_mem_affineSquareAmbientPullback_not_mem_half`;
- `affineSquareAmbientPullback_half_ne`.

The module also defines the minimal assembly record
`CountableRefinedCellCoverCertificate`.  Its `refined_cover` field records the
fact that cannot be recovered from per-index shrinking.

The first root focused replay reached only a name-resolution issue: the local
`Plane` abbreviation was ambiguous under the imported namespace opens and its
unqualified `NSRSAmbient` was unavailable.  The module now uses the unique
fully qualified alias
`AffinePlane := VPSP.G2_2AffineSheetSkeleton20260923.Plane` in every local
annotation and drops the conflicting namespace open.  No statement or proof
object changed.

After the name repair, root focused replay passed for all five printed
endpoints.  Each endpoint reports either no axioms or only the standard
`propext`, `Classical.choice`, and `Quot.sound` whitelist; there is no
`sorryAx` or project axiom.

Status: `passed_scoped; registered`.  The post-registration
`FlowAArchitectureProofs` build completed with 10,016 jobs.  The trusted
source check and transitive trusted-boundary replay passed and checked 16,521
VPSP declarations with only the same three standard foundations.

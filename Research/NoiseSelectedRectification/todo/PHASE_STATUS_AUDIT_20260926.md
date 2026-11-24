# Phase status audit (2026-09-26)

This audit is generated from `todo.json` and current evidence files. It does not promote conditional middleware to completed research claims.

## N0 — Freeze the NSR-S theorem class and hostile comparator boundary

- status: `completed`
- stage: `active`
- completed substeps: 19
- remaining: None for N0. The next route must preserve this boundary: no atlas, summable sequence, posterior law, target measure, or externally supplied radius/remainder field may enter the skeleton.

## N1 — Derive local normal coordinates and reciprocal Gram volume from NSR-S geometry

- status: `in_progress`
- stage: `active`
- completed substeps: 200
- remaining: The pure-dimensional N1 finite-noise route and its finite total-mass endpoint are closed under the explicit ownership, nonempty-fibre, stratum-dimension, and closed-grid budget hypotheses. Remaining work is the N2/N3 small-noise cell-limit and posterior assembly gates.

## N2 — Derive one common physical allocation and Gaussian envelope

- status: `in_progress`
- stage: `active`
- completed substeps: 128
- blocked interfaces:
  - `N2_NORMAL_TO_PHYSICAL_SPEC`: `blocked`; evidence files present: `True`
  - `N2_GLOBAL_LABEL_INJECTIVITY`: `retired`; repeated-label weighted owner budget replaces this route
  - `N2_UNIFORM_FIBRE_CARD`: `retired`; cardinality charging is optional middleware, not the active route
  - `N2_EPSILON_PHYSICAL_TRANSPORT`: `blocked`; evidence files present: `True`
  - `N2_DISJOINTIFICATION_TO_COV_IMAGE`: `blocked`; finite Lean countermodel and evidence files present: `True`
- remaining: Generic physical chart/Hausdorff transport remains conditional; the fixed affine physical-slice COV/Hausdorff calibration is now explicitly closed. Compact-head and noncompact normal-tail middleware are available conditionally. Disjointification image obstruction and typed normal-to-physical Spec obligations are recorded. Remaining generic obligations are one common physical G_q/cell-integral majorant, an alternative remainder/subset assembly around the obstruction, countable small-noise assembly, and an actual caller supplying the common-tail premises to the new assembly theorem. The inverse-image subcell middleware supports refinement callers with explicit source inclusion and inverse agreement, while arbitrary disjointified allocation image shape remains unresolved.

## N3 — Prove NSR-S posterior selection and minimum-codimension competition

- status: `in_progress`
- stage: `active`
- completed substeps: 45
- blocked interfaces:
  - `N3_FIXED_CELL_PHYSICAL_CALLER`: `blocked`; evidence files present: `True`
  - `N3_PURE_FINITE_NOISE_TO_BL_TAIL`: `blocked`; evidence files present: `True`
- remaining: Derive fixed-cell normal-coordinate limits, common physical G_q tail domination, and global posterior/BL assembly from N1/N2; the constant-one and bounded-observable complement terms are now both closed; a negative N2→N3 obstruction records that weighted tails alone do not force cemetery convergence.

## N4 — Close sharpness with a realised escaping posterior

- status: `completed`
- stage: `preceding_stage_archive`
- completed substeps: 2

## N5 — Close the radial OU calibration without borrowing the NSR-S conclusion

- status: `completed`
- stage: `preceding_stage_archive`
- completed substeps: 16
- remaining: None for the declared midpoint preterminal calibration. A target/time-uniform route and all terminal characteristic/RLF claims remain separate until a common advected L1 envelope is proved; they are explicitly outside this completed calibration task.

## N6 — Final theorem and source gate

- status: `pending`
- stage: `active`
- completed substeps: 0

## 2026-09-26 N2 InjOn image characterization update

The disjointification image middleware now requires injectivity only on the union of the source cover, rather than globally.  It remains conditional and does not close current generic physical allocation transport.

## 2026-09-26 N3 whole promoted-region remainder update

The registered `N3PromotedRegionRemainderClosure20260926.lean` proves vanishing rescaled likelihood on the complement of the whole promoted region, plus a bounded-test gap envelope.  Its scope is global; it does not infer cell-level image or gap transport.

## 2026-09-26 N2 Gq-budget uniform-tail caller update

The registered `N2GqBudgetUniformTailCaller20260926.lean` composes the intrinsic owner-budget Spec constructor with the uniform normalized-tail consumer.  Its physical domination and image-transport inputs remain explicit; no generic transport claim is promoted.

## 2026-09-26 N1 positive tangent Jacobian update

The registered `P2N1JointJacobianPositiveTangent20260926.lean` atom transfers positivity from the actual Euclidean inverse derivative normDet to the live tangent equivalence. It remains local differential middleware and does not close the external area/coarea bridge.

## 2026-09-26 reconciliation update

The two former N2 injectivity/cardinality rows are retired from the active proof
route.  The new N2 image countermodel and N3 pure finite-noise-to-BL tail
obstruction are registered in the ledger and do not promote downstream claims.

## Verification commands

- `jq empty Research/NoiseSelectedRectification/todo.json`
- `python scripts/NSRAuditCoverage.py`
- `lake env lean scripts/NSRTrustedBoundary.lean`
- `git diff --check`

The active second-stage chain remains N1/N2/N3 in progress with N6 pending; preceding-stage N4/N5 are archived and do not count toward active completion.

## 2026-09-26 N2 image owner-fibre budget update

`tsum_measure_image_disjointifyCover_fiber_le_owner_region` adds the conditional owner-fibre image measure budget under source-union `InjOn`, image-piece measurability, and owner containment.  The current physical allocation still lacks the combined certificate, so `N2_DISJOINTIFICATION_TO_COV_IMAGE` remains blocked.

## 2026-09-26 N2 affine image measurability update

`N2AffinePhysicalImageMeasurability20260926.lean` proves the exact affine promoted physical image is measurable after rewriting it as the normal-window/tangent-base product. This closes an affine positive-instance atom only; generic disjointified-cell image transport remains blocked.

## 2026-09-26 N2 affine image-union and ENNReal COV audit

The affine image module now also proves measurability of the countable union of promoted affine cell images. A parallel type audit records that the generic canonical-subcell COV theorem is real-valued Bochner, while ambient volume is ENNReal; no unverified volume specialization is retained.

## 2026-09-26 N2 affine image disjointness update

The affine image module now transfers source-cell disjointness to pairwise disjoint image cells using the explicit chart left inverse. This remains affine-scoped and does not close generic allocation injectivity.

## 2026-09-26 N2 affine volume reassembly update

The affine image module now proves exact ambient volume reassembly: the countable union volume equals the tsum of the pairwise-disjoint image-cell volumes. This remains affine-scoped and does not supply generic ENNReal/Hausdorff transport.

## 2026-09-26 N2 affine full image reassembly update

The affine image module now identifies the full union of image cells with the normal-window rectangle times the tangent axis via the full-cylinder source identity and chart right inverse. Generic promoted-allocation image identification remains blocked.

## 2026-09-26 N2 affine volume and Bochner-to-ENNReal updates

The affine positive-instance volume identification is registered, and a typed analytic bridge now converts integrable a.e.-nonnegative real Bochner COV equalities to `ENNReal.ofReal` lintegral equalities. Neither result supplies generic Hausdorff/zero-fibre transport.

## 2026-09-26 N1 pair-specific core measurability update

The pair-specific producer boundary now has registered measurable core/cross-image atoms, an a.e. candidate-cover adapter with measurability discharged internally, and exact emptiness for inactive pairs. Local COV, boundary-nullity, and literal physical identification remain explicit.

## 2026-09-26 N1 H¹ boundary-null adapter update

The pair-specific core module now instantiates its a.e. candidate-cover adapter with the existing literal Euclidean H¹ boundary-null theorem. Boundary-nullity is therefore discharged for the H¹ source measure; local COV and two-dimensional physical identification remain open.

## 2026-09-26 N1 ambient-volume boundary-null update

The literal affine zero fibre and every canonical boundary remainder are now proved ambient-volume null by an exact product-coordinate calculation. This discharges the volume-source boundary-null premise; the H¹/2D dimensional bridge and local COV remain explicit.

## 2026-09-26 N1 density-boundary nullity update

The boundary-volume module now also proves zero mass after arbitrary ambient-volume withDensity, retaining boundary measurability explicitly. This supports corrected density restrictions but does not bridge H¹ to 2D physical measures.

## 2026-09-26 N1 restricted-density boundary handoff

The boundary-null module now covers every restricted ambient-volume source with arbitrary density, without requiring measurability of the restriction set. This supports source-component bookkeeping but does not close local COV or H¹-to-2D identification.
## 2026-09-26 N1 label-zero pair COV bridge

`N1AffinePairC1SubsetCOVWrapper20260926.lean` additionally proves the
`HasAffineAlignedMeasurableSubsetCOV` handoff when the external pair child is
literally zero. The arbitrary-child wrapper remains
`HasAffineAllChildMeasurableSubsetCOV`; neither result identifies the measurable
core cross-image candidate with a refined tube cell or supplies hereditary
local-COV for that candidate.

## Second-stage replay update (2026-09-26)

The active N1/N2/N3 replay now includes three additional kernel-checked atoms:
finite affine intrinsic-H¹ observable transport, an affine weighted physical-tail
caller under explicit encoded-H¹ summability, and a Dirac bounded-Lipschitz test
and constant-one normalization consequence. They are registered in `todo.json`,
with evidence and ledger entries. None supplies generic nonlinear coarea,
physical allocation image identification, cross-cell tails, or the final NSR-S
posterior theorem. QTDS and all preceding-stage archives remain outside this
phase.

## N2→N3 obstruction update (2026-09-26)

`N2N3WeightedTailObstruction20260926` is registered as a negative boundary
atom. It proves that weighted physical tail decay alone does not determine a
cemetery observable limit, so explicit observable domination and common
reassembly remain required. This closes a proof obligation about the boundary
of the method; it does not close N3 physical cell transport.


## N2 bounded-observable tail update (2026-09-26)

The affine weighted observable-tail adapter is now registered and replayed. It
converts explicit bounded nonnegative observable and affine physical-mass bounds
into a finite-head weighted observable tail under weighted encoded-H¹ summability.
All physical transport and posterior-identification fields remain caller
premises.


## N3 finite-head cemetery-tail update (2026-09-26)

The finite-head cemetery-tail adapter is registered and replayed. It connects
the existing omitted-observable tail interface to cemetery control under an
explicit eventual domination premise, while leaving physical image transport
and the true posterior assembly open.


## N3 finite-head ratio/cemetery bridge update (2026-09-26)

The ratio/cemetery bridge now accepts a genuine omitted observable tending to
zero, rather than a degenerate constant-zero specialization. It composes only
caller-supplied finite-head cell limits, decomposition identities, denominator
limits, and nonzero normalization with the order-theoretic squeeze step.


## N2 source-to-physical obstruction update (2026-09-26)

A kernel-checked countermodel now records that a zero intrinsic source bound can
coexist with unit mass under an unrelated physical measure. This keeps the
source-to-physical Hausdorff/COV transport requirement explicitly blocked and
identifies the missing Jacobian/COV hypothesis.


## N2 obstruction strengthening (2026-09-26)

The source-to-physical obstruction now also has a direct negated universal
statement, making the missing measure relation logically explicit rather than
only existentially witnessed.

## N6 source-gate audit (2026-09-26)

Added `N6_SOURCE_GATE_AUDIT_20260926.md`. N6 is explicitly pending with a
blocked final-composition interface: the current trusted-boundary and coverage
checks validate the registered source graph, but N3 physical image/gap
transport and same-allocation posterior reassembly are still absent. The audit
therefore records the gate without promoting N6.


## N3 whole-region/cellwise obstruction update (2026-09-26)

A finite Bool countermodel now records that whole-region complement control does
not imply individual-cell complement control. The N3 fixed-cell caller therefore
continues to require cross-cell exclusion or a cell-specific decomposition.


## N2 absolute-continuity gate update (2026-09-26)

The source-to-physical nullity route now has an exact absolute-continuity
criterion. The current physical Spec fields do not supply `ν ≪ μ`, so the
condition remains part of the blocked N2 interface.

## Explicit blocked-interface normalization (2026-09-26)

The active plan now names two previously implicit gates explicitly in
`todo.json`: `N1_GENERIC_PHYSICAL_COAREA` and
`N2_COMMON_PHYSICAL_GQ_MAJORANT`. Their evidence and next actions identify the
missing nonlinear physical transport and shared epsilon-dependent domination;
this is a status clarification, not a completion claim.

## N3 denominator-floor boundary update (2026-09-26)

`N3WholeEvidenceFloorSingleCellObstruction20260926` gives a two-cell
nonnegative countermodel with aggregate floor `1 ≤ d false + d true` and
`d false = 0`. Thus whole-region or finite-head evidence floors do not imply
cellwise denominator positivity; the N3 fixed-cell caller retains an explicit
nonzero-limit or positive-mass premise. Full replay is now 10,219 jobs,
18,431 trusted-boundary declarations, and 669 cited / 1,569 import-closure
sources with no missing or uncovered sources.

## N1/N2 constructive atom replay update (2026-09-26)

The N1 relative-core radius monotonicity/closed-half-ball bookkeeping atom and
the N2 shared physical-majorant finite-head/budget adapters are now
kernel-checked and registered. They strengthen the middleware layer without
closing the physical image/Hausdorff transport gates. Current replay is
10,222 jobs, 18,437 trusted-boundary declarations, and 671 cited /
1,572 import-closure sources with zero missing or uncovered sources.

## Second-stage constructive batch update (2026-09-26)

N1 now has a direct core-to-child/cross-image subset bridge; N2 has a
three-family shared finite-head adapter for evidence, BL, and cemetery/error
observables; N3 has an explicit positive-denominator gate and a sufficient
nonnegative-head positivity lemma. These are verified middleware results and
leave physical image/Hausdorff transport and final posterior reassembly open.
Replay: 10,225 jobs, 18,444 trusted-boundary declarations, 674 cited /
1,575 import-closure sources, zero missing or uncovered.

## N3 finite-head support boundary update (2026-09-26)

A countable singleton-cell countermodel now formally records that every finite
head misses a nonempty cross-cell piece. The finite-support/cell-exclusion
premise therefore remains explicit in N3. Replay: 10,226 jobs, 18,446
trusted-boundary declarations, 674 cited / 1,576 import-closure sources,
zero missing or uncovered.

## N1 affine core/boundary intersection nullity (2026-09-26)

`N1AffineCoreBoundaryIntersectionNull20260926` adds a kernel-checked boundary
handoff: the difference between a fixed pair cross-image and its
relative-interior core is contained in the canonical boundary remainder, and
is therefore null under a null-boundary measure. This does not alter the
blocked physical COV/coarea interfaces or claim global coverage. Evidence:
`todo/N1_AFFINE_CORE_BOUNDARY_INTERSECTION_NULL_EVIDENCE_20260926.md`.

## Latest N1/N2/N3 constructive batch (2026-09-26)

N1 gained the boundary-remainder nullity handoff, N2 gained a separate-budget
common-head adapter, and N3 gained an eventual absolute ratio bound under
positive denominator convergence. These strengthen local middleware only;
physical image/Hausdorff transport and final posterior composition remain
blocked. Current trusted boundary: 18,451 declarations; coverage: 675 cited /
1,579 import-closure, zero missing or uncovered.

## Latest N1/N2/N3 atom update (2026-09-26)

The latest local additions close only boundary-nullity, separate-envelope
finite-head aggregation, and an analytic quotient bound. Generic physical
image/Hausdorff/coarea transport and final posterior composition remain
blocked. Current coverage is 675 cited / 1,579 import-closure sources and
trusted boundary is 18,451 declarations.

## Latest N1/N2/N3 atom update (2026-09-26)

N1 now has countable boundary-null union handoff, N2 has restriction-level
absolute-continuity/null-transfer middleware, and N3 has the vanishing-
numerator positive-denominator ratio limit. These remain local analytic or
measure-theoretic interfaces; generic physical transport and final assembly
remain blocked. Replay: 10,232 jobs, 18,456 trusted-boundary declarations,
676 cited / 1,582 import-closure sources, zero missing or uncovered.

## Latest constructive batch update (2026-09-26)

N1 now has a global countable boundary-null union handoff; N2 has transitive,
restriction-level absolute-continuity composition; N3 has a signed nonzero
Denominator ratio absolute bound. These are local middleware results only;
physical image/Hausdorff transport and final posterior composition remain
blocked. Replay: 10,235 jobs, 18,457 trusted-boundary declarations, 680
cited / 1,585 import-closure sources, zero missing or uncovered.

## Final batch update (2026-09-26)

The latest verified middleware closes indicator-integral reassembly under the
N1 a.e. union bridge, the covered-cell converse for source/physical absolute
continuity in N2, and a finite-head ratio upper bound in N3. These results do
not infer physical image/coarea transport or final posterior composition.
Replay: 10,238 jobs, 18,471 trusted-boundary declarations, 683 cited /
1,588 import-closure sources, zero missing or uncovered.

## Post-final middleware replay (2026-09-26)

The second-stage N1 restricted-measure handoff and N3 finite-head lower-bound
adapter are now registered and kernel checked. N2 remaining-atom scan confirms
that only the three physical interfaces already marked blocked remain: promoted
nonlinear image identification, Hausdorff/coarea transport, and
epsilon-dependent physical normalized domination. Full replay remains at 10,238
jobs; trusted boundary checks 18,471 declarations; coverage is 684 cited /
1,590 import-closure sources, with zero missing or uncovered. N6 remains pending.

## Final replay after lower-bound registration (2026-09-26)

The N3 finite-head lower-bound adapter is included in the full import graph.
Full replay completed 10,240 jobs; trusted-boundary replay checked 18,471 VPSP
declarations; coverage reports 685 cited / 1,590 import-closure sources, with
zero missing or uncovered. The second-stage scope remains N1/N2/N3 and N6 is
still pending behind the explicitly blocked physical gates.

## Final interval-adapter replay (2026-09-26)

The registered N3 finite-head interval adapter combines the checked lower and
upper bounds into an eventual closed ratio interval. Full replay remains
successful (10,240 jobs); trusted-boundary replay now checks 18,473 VPSP
declarations; coverage is 686 cited / 1,591 import-closure sources, with zero
missing or uncovered. N6 remains pending behind physical transport and global
posterior assembly gates.

Authoritative replay count after importing the interval adapter: 10,241 jobs
completed; 18,473 trusted-boundary declarations; 686 cited / 1,591 closure
sources, missing 0 and uncovered 0.

## N1 weighted finite-head replay (2026-09-26)

`N1PureDimensionalWeightedFiniteHead20260926` upgrades the pure-dimensional
finite-noise allocation to a bounded nonnegative index-weighted tail, with the
explicit scalar condition `C * eta < delta`. It is an ENNReal envelope
middleware result and does not close physical transport or cell limits. Full
replay completed 10,242 jobs; trusted boundary checked 18,473 declarations;
coverage is 687 cited / 1,592 import-closure sources, missing 0 and uncovered 0.

## Registered-producer reconciliation (2026-09-26)

The active task lists now describe five already registered local/conditional
producers that had been absent from the summaries. Focused Lean checks pass for
all five; trusted boundary remains 18,473 declarations and coverage remains
687 cited / 1,592 import-closure sources with zero missing or uncovered. Their
explicit scopes do not close generic physical transport or N6.

## N2 density and N3 obstruction replay (2026-09-26)

The N2 bounded-density transfer is now in the trusted graph as a conditional
measure interface. The repaired N3 whole-region/per-cell countermodel is also
registered and rules out an invalid gap inference. Full replay: 10,244 jobs;
trusted boundary: 18,476 declarations; coverage: 689 cited / 1,594 closure
sources; missing 0 and uncovered 0.

## N2 density/majorant composition replay (2026-09-26)

The new N2 consumer is registered and kernel checked. It narrows the physical
majorant interface to an explicit `withDensity` and source-majorant certificate
without closing chart transport. Full replay completed 10,245 jobs; trusted
boundary checked 18,477 declarations; coverage is 689 cited / 1,595 closure
sources, missing 0 and uncovered 0.

## N2 density-tail consumer replay (2026-09-26)

`N2PhysicalDensityTailConsumer20260926` now supplies one parameter-uniform
finite head for physical `withDensity` cell tails from a finite source
majorant. It keeps actual density and transport hypotheses explicit. Full
replay completed 10,246 jobs; trusted boundary checked 18,478 declarations;
coverage is 690 cited / 1,596 closure sources, missing 0 and uncovered 0.

## N2 parameter-dependent density replay (2026-09-26)

The density-tail consumer now allows parameter-dependent densities under one
uniform bound and source-majorant budget. Full replay: 10,247 jobs; trusted
boundary: 18,479 declarations; coverage: 690/1,597; evidence paths: 129,
missing 0 and uncovered 0.

## N3 physical observable-tail replay (2026-09-26)

The bounded-observable consumer now converts the parameter-dependent physical
mass tail into a uniform observable tail under explicit source and density
certificates. Full replay: 10,248 jobs; trusted boundary: 18,480 declarations;
coverage: 690/1,598; evidence paths: 130, missing 0 and uncovered 0.

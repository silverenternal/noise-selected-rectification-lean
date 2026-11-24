# 00->05 current gate reconciliation (2026-09-14)

Status: **current-state evidence index.** This supplements, rather than
rewrites, the historical `00_05_completion_audit_20260912.md`. It reconciles
the 00->05 gate order with the current ledger, the 2026-09-14 full-tree
replay, and the active one-week Q2 constraint. A passed child atom never
promotes its parent gate.

| Phase and gate | Current status | Authoritative evidence | Remaining condition or disposition |
| --- | --- | --- | --- |
| 00 / G0-1 | `passed` | `00_baseline_and_claim_ledger.md`; ledger row G0-1; submitted commit `2825f90077feeaa2dc9e02c40b3291dd60ff588a` | Existing JMAA result remains frozen baseline. |
| 00 / G0-2 | `passed` | `G0_reproducibility_log.md`; the latest full-tree replay completed 9470 jobs on 2026-09-18. The current registered target replay and `lake env lean scripts/NSRTrustedBoundary.lean` check 12,525 declarations. Coverage reports 339 cited Lean sources and 822 local sources in the current trusted import closure; 0 missing and 0 uncovered cited sources. | This is reproducibility evidence only. It proves no G1--G4 theorem. |

Update 2026-09-18: after registering the measurable owner-index and R7 second-half
atoms, the replay completes 9474 jobs; the trusted boundary checks 12536
declarations, and coverage is 343 cited / 826 closure with 0 missing and 0
uncovered sources. These counts remain reproducibility evidence only.
| 01 / G1-1 | `passed` | ledger G1-1 row; `G1_IEVLEV_PRIMARY_RECOVERY_20260914.md`; `G1_COMPARATOR_COMPLETION_AUDIT_20260912.md` | Named comparator theorem statements now have source-anchored scope decisions. This does not close G1-2 or promote the NSR-S target. |
| 01 / G1-2 | `in_progress`, deferred by sprint unless a paper predecessor | ledger G1-2 row; `G1_2_LITERAL_TRANSLATION_STATUS_20260913.md`; `G1_2_MINEA_MAJORANT_TRANSLATION_EVIDENCE_20260913.md`; `G1_2_AMBIENT_HEAD_FINITE_RECTANGLE_EXHAUSTION_AUDIT_20260914.md`; `G1_2_FINITE_SATURATED_ALLOCATION_BLUEPRINT_AND_COUNTERMODEL_20260915.md`; `G1_2_EUCLIDEAN_CHART_TRANSITION_AND_COMMON_WINDOW_AUDIT_20260915.md`; `G1_2_MEASURABLE_PHYSICAL_ALLOCATION_BOUNDARY_20260915.md`; `G1_2_SOURCE_INDEXED_SATURATED_REDISTRIBUTION_ROUTE_AUDIT_20260915.md`; `G1_2_INTERNAL_REMAINDER_TAIL_SCOPE_AUDIT_20260915.md`; `G1_2_INTERNAL_REMAINDER_GAP_OBSTRUCTION_20260915.md`; `G1_2_FINITE_SOURCE_HEAD_BOUNDED_MULTIPLICITY_AUDIT_20260915.md`; `G1_2_REFINED_PHYSICAL_BASE_OWNER_INTERFACE_AUDIT_20260915.md`; `G1_2_PERIODIC_EXPLICIT_OWNER_POSITIVE_EVIDENCE_20260915.md`; `G1_2_ALLOCATED_RECTANGLE_ZERO_BASE_OBSTRUCTION_20260915.md`; `G1_2_CYLINDRICAL_NORMAL_DOMAIN_ATOM_EVIDENCE_20260915.md` | The fixed physical pointwise-majorant, unconditional finite-head ambient-exhaustion, source-indexed base-partition/saturation, automatic internal-gap/a.e.-nullity, finite-source-head bounded-multiplicity, and allocation-intersection-to-own-base routes are retired/failed. Kernel-checked least-index models give positive-volume cells with empty own zero slice, including after intersecting a compact-core local rectangle with a source-containing allocated cell; the smooth residual model also gives an internal cell with an escaping low-energy sequence and no uniform gap. Finite local rectangles can cover a compact core and their supplied bounds can be aggregated with repeated charges, but this is not a single-use allocation charge. The new cylindrical-domain atom derives exact local normal-window/base product structure and charge only when that geometry is supplied in one chart; it does not construct compatible pieces across charts. The already-proved Gaussian tail applies only outside the promoted allocation. Source-local Borel coordinate sections do not construct a global physical-base owner or section-controlled descendants. The periodic isolated witness is a scoped positive exception: its explicit translation boxes are disjoint product-coordinate owners with summable ambient Gaussian charge, and every finite root head has a derived common F-local radius; the coefficient is not identified with live `G_q`, and no all-root F-local radius follows from the current germ transport. A live general successor must add and derive NSR-S geometry that excludes these models: normal-window compatibility plus an ambient-to-base measurable section, allocated-to-slice image realization, and uniform/summable quantitative weight, or a model-specific internal gap/nullity proof. Cell-level owner incidence and overlap≤1 are now derived. |
| 02 / G2-1 | `in_progress`, deferred by sprint unless a paper predecessor | ledger G2-1 row; `N1_GEOMETRIC_AREA_ASSEMBLY_EVIDENCE_20260913.md`; `G2_GLOBAL_FIBRE_COAREA_BRIDGE_BLOCKER_EVIDENCE_20260913.md`; `N1_ACTUAL_ZERO_SLICE_LITERAL_HAUSDORFF_EVIDENCE_20260915.md` | Local Borel-subcell area identity passes, including compact/Borel actual images for closed tangent subcells; global fibre/coarea and countable physical assembly do not. |
| 02 / G2-2 | `in_progress`, deferred by sprint unless a paper predecessor | ledger G2-2 row; `G2_2_GLOBAL_TAIL_OBLIGATION_AUDIT_20260912.md`; `G2_2_CANONICAL_SLICE_CHARGE_EVIDENCE_20260913.md`; `G2_COMPACT_CONSTANT_RANK_CORE_MASS_EVIDENCE_20260915.md`; `G1_G2_LEAN_TONELLI_AUTOMATION_EVIDENCE_20260915.md` | Conditional and canonical slice budgets pass. A compact constant-rank literal core now has a finite actual-rectangle normalized mass bound with repeated local charges, and Borel-coordinate Tonelli is formalized. The physical cross-cell charge/tail implication and countable single-charge accounting remain open. |
| 02 / G2-3 | `in_progress`, deferred by sprint unless a paper predecessor | ledger G2-3 row; `G2_ACTUAL_RESIDUAL_WEAK_LAW_EVIDENCE_20260913.md`; `G2_3_POSTERIOR_REASSEMBLY_AUDIT_20260913.md` | Witness-level probability laws do not provide the general NSR-S BL theorem. |
| 03 / G3-1 | `blocked` by G2 | ledger G3-1 row; `G3_FINITE_NOISE_PROBABILITY_CURVE_EVIDENCE_20260913.md`; `G3_GLOBAL_WEAK_PDE_BLOCKER_AUDIT_20260913.md` | Fixed-noise curve is proved; static theorem and uniform compact-time estimates are absent. |
| 03 / G3-2 | `blocked` by G2 and independent PDE gaps | ledger G3-2 row; `G3_FINITE_NOISE_CENTERED_SOURCE_EVIDENCE_20260913.md`; `G3_NOISE_UNIFORM_WEAK_SOURCE_LIMIT_EVIDENCE_20260918.md` | Conditional dominated-convergence/division bridge is checked, but NSR-S still lacks a noise-independent integrable source majorant, a.e. source limit, and nonzero limiting evidence; no unconditional weak PDE limit or uniqueness result. |
| 04 / G4-1 | `blocked` by G3 and operator gaps | ledger G4-1 row; `G4_DISSIPATION_STATIONARITY_ALGEBRA_EVIDENCE_20260914.md`; `G4_FINITE_DIMENSIONAL_DISSIPATION_BRIDGE_EVIDENCE_20260918.md`; `G3_G4_evidence_20260912.md` | The new finite-dimensional operator bridge proves `E'=-2‖Av‖²` plus stationarity implies `Av=0` and transports the value through an explicitly invariant domain, but it does not derive that identity or domain/graph closure for the NSR-S/OU generator. Solution theory and global convergence remain absent. |
| 05 / ledger | `maintained` | `05_execution_ledger.md`; this reconciliation; `15_one_week_q2_submission_delivery_standard_20260915.md` | New work must record its source/proof/audit evidence and an honest status before any gate promotion. |

2026-09-24 matrix update: the registered
`R4CompactPointwiseDomination20260924` entry belongs only in the `05 / ledger`
row.  It contributes three literal compact-cylinder pointwise comparisons;
it does not satisfy any G0--G4 condition, nor the R4 normalizer, ratio,
normalized-law, comparator, or manuscript gate.

## Active-paper constraint and its boundary

2026-09-15 reconciliation addendum: `G1_2_PERIODIC_SHEET_PRODUCT_SATURATION_EVIDENCE_20260915.md`
records an explicit periodic-sheet realization of normal-window product
saturation and unique physical ownership.  `G2_COMPACT_CORE_COUNTABLE_TAIL_AGGREGATION_EVIDENCE_20260915.md`
records the terminal analytic assembly of a compact core and a disjoint,
uniformly budgeted countable physical tail.  Both are checked scoped atoms:
neither derives the missing general physical charge transport, so G1-2 and
G2-2 remain `in_progress`.

From 2026-09-15 through the Sep 22 decision,
`15_one_week_q2_submission_delivery_standard_20260915.md` controls task
admission where it conflicts with earlier sprint documents, retaining their
proof, source, audit, reproducibility, and claim-language conditions
cumulatively. The active R7 exact
logarithmic-tail manuscript has a reproducible current twenty-two-page,
thirteen-input build with double compilation, but its direct log-tail proof
chain remains incomplete: the registered local fibre, cutoff, and tail atoms
still lack the full actual moving-phase asymptotics and the required global
bridge. The build has
embedded-font, and rendered-page checks in
`R7_RICHTER_1985_POST_INTEGRATION_INDEPENDENT_AUDIT_20260914.md`,
`R7_FATALOV_2017_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`, and
`R7_FREIRE_VARGAS_2018_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`, with
the current fixed-codimension input independently audited and replayed in
`R7_FIXED_ARBITRARY_CODIMENSION_CRITICAL_GAUSSIAN_ESCAPE_INDEPENDENT_AUDIT_20260915.md`
and `R7_FIXED_ARBITRARY_CODIMENSION_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`.
The matrix joint-TV theorem is integrated and reproducibly replayed in
`R7_ANISOTROPIC_FIXED_CODIMENSION_JOINT_TV_INTEGRATION_REPLAY_20260915.md`
and passes the assembled-source independent audit in
`R7_ASSEMBLED_EIGHTEEN_PAGE_INDEPENDENT_AUDIT_20260915.md`.
The eleventh input is the fixed-codimension polynomial normal-coefficient
phase theorem. Its normalizer and joint-TV nodes pass
`R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_NORMALIZER_EVIDENCE_20260915.md` and
`R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_JOINT_TV_AUDIT_20260915.md`; its
assembled source and twenty-page replay pass
`R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_POST_INTEGRATION_AUDIT_20260915.md`
and `R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_MANUSCRIPT_REPLAY_20260915.md`.
The twelfth input is the fixed-matrix polynomial phase theorem. Its proof,
independent calculation audit, and repaired post-integration audit are
`R7_FIXED_MATRIX_POLYNOMIAL_PHASE_EVIDENCE_20260915.md`,
`R7_FIXED_MATRIX_POLYNOMIAL_PHASE_INDEPENDENT_AUDIT_20260915.md`, and
`R7_FIXED_MATRIX_POLYNOMIAL_PHASE_POST_INTEGRATION_AUDIT_20260915.md`.
The thirteenth input is the fixed two-branch matrix polynomial phase theorem:
its reciprocal-determinant sign weights, three normalizer regimes, and
joint-TV limits pass the conventional proof, independent calculation audit,
and source/render audit in
`R7_BRANCH_FIXED_MATRIX_POLYNOMIAL_PHASE_EVIDENCE_20260915.md`,
`R7_BRANCH_FIXED_MATRIX_POLYNOMIAL_PHASE_INDEPENDENT_AUDIT_20260915.md`, and
`R7_BRANCH_FIXED_MATRIX_POLYNOMIAL_PHASE_POST_INTEGRATION_AUDIT_20260915.md`.
The explicit unequal-determinant member disproves a universal fair-sign
extension.  These proof and audit results remain exact-family work, not a
priority conclusion.
The earlier eleven-page hash record is retained in
`R7_BILODEAU_ELEVEN_PAGE_DELTA_INDEPENDENT_AUDIT_20260914.md`. It includes
the scoped log-power/asymmetric-coefficient refinements, the oscillatory
coefficient boundary, the one-sided reciprocal-Cesaro sign criterion, and an
exact fixed-finite-codimension cumulative-coordinate joint-TV family,
but its primary-source comparison remains incomplete. The relevant Watanabe
2001 journal Theorems 1--2 are checked in
`R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`, and Ievlev's related
compact-minimum critical-log theorem is checked in
`R7_DIRECT_NONCOMPACT_LOGTAIL_COMPARATOR_20260914.md`. Both are non-including
at their displayed scopes. Piterbarg--Fatalov (1995) is now recovered from
Math-Net and compared at printed Theorems 3.3--3.4 in
`R7_PITERBARG_FATALOV_MATHNET_PRIMARY_THEOREM_COMPARISON_20260914.md`; its
compact-manifold/finitely-many-boundary-minima scalar asymptotics do not
instantiate R7 at that displayed scope. Hwang (1980) is likewise recovered
and checked at Theorems 2.1 and 3.1 in
`R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260914.md`; its finite-minimum
and compact-manifold weak limits do not instantiate R7 at their displayed
scope. The previous Hwang retrieval boundary records only failed routes.
Bolthausen (1987) and Bilodeau--Tang--
Stringer (2023) have also been read at their displayed theorem pages and
boundedly compared in the current manuscript. Richter (1985) is additionally
recovered at its theorem pages for moving distant Gaussian Borel sets; it
does not directly instantiate R7's fixed noncompact likelihood fibre,
coercivity loss along that fibre, phase transition, or escape-coordinate TV
conclusion. Fatalov (2017) is recovered, independently audited, and
boundedly integrated: its compact one-dimensional minimizer manifold and
scalar tail-probability conclusion do not directly instantiate R7. These
finite comparisons are not exhaustive. Further direct noncompact small-noise
comparisons are required, so R7 remains
`priority_unverified`, not `submission_ready` or a general 00->04 gate
completion. `R7_DIRECT_COMPARATOR_GAP_MAP_20260915.md` now restricts the next
R7 primary-recovery route to Hwang-1980 citation-chain theorems that actually
relax compactness or tightness in the same normalized-Laplace setting; its
replayable graph response is discovery evidence only, never theorem evidence.

The R4 fallback likewise remains `priority_unverified` under
`R4_DIRECT_UNIFORM_DEGENERATE_RETRIEVAL_EVIDENCE_20260914.md`, which recovers
strong but non-subsuming partial precedents and retains an unread direct lead,
and its reproducible four-page source replay is recorded in
`R4_CURRENT_MANUSCRIPT_REPLAY_20260914.md`. The apparent NASA NTRS reprint
route was checked and retired because its official record is metadata-only;
this leaves the source theorem-level unread rather than non-including. The
fresh full recovery replay in
`R4_CONNOR_CURTIS_FARRELLY_PRIMARY_COMPARATOR_AUDIT_20260915.md` records the
public route as `source_limited`: no publisher, index, archive, NTRS, or
version-cluster response supplied a theorem page. The sprint constraint
defers unrelated G2--G4 expansion; deferral is a priority decision, not a
claim that their mathematical blockers have disappeared.

## Next gate-respecting actions

1. Recover readable primary theorem text for the closest R7/R4 comparator and
   make a hypothesis/conclusion comparison, or retain the corresponding route
   as source-limited.
2. Integrate only independently audited, scope-matched R7/R4 atoms into the
   active manuscript; preserve the priority boundary.
3. Resume G1 then G2 only when the sprint constraint ends or an exact active
   paper dependency is recorded. G3 and G4 remain blocked until their stated
   upstream gates have passed.

## 2026-09-18 hard-proof continuation

The current sprint added three kernel-checked conditional advances without
promoting a parent gate: (i) finite-rectangle pointwise witness extraction for
an allocated zero-fibre restriction (`G1_2CompactRectangleAllocatedWitnessConditional20260918.lean`),
(ii) countable and eventually-empty finite physical-charge transport
(`P2NSRSCountablePhysicalChargeTransport.lean`), and (iii) the scalar R7
moving-head deficit limit conditional on deficit convergence and vanishing
head/tail error (`R7MovingHeadDeficitConditionalLimit.lean`). Their evidence
files and the execution ledger record the exact hypotheses and remaining
bridges. G1-2, G2-1, G2-2, G2-3 and R7 therefore retain their prior statuses.

The same replay registered a finite weighted posterior BL reassembly atom
(`P2PosteriorFiniteWeightedReassembly.lean`) and a fixed-noise compact-time
uniform-continuity atom (`P3FiniteNoiseUniformCompact.lean`). These strengthen
the local G2-3 and G3 evidence; the global NSR-S tail, noise-uniform limit,
weak-PDE, and source-identification obligations remain open.

The compact-core route was also stress-tested by the pure set-theoretic model
`G1_2CompactCoreCoverageGapCounterexample20260918.lean`: compact-core cover
`K ⊆ ⋃ R_n` together with `K ⊆ Z` does not imply allocated-piece coverage
`A ∩ Z ⊆ ⋃ R_n`. This is the exact premise required by the conditional
allocated-rectangle witness, so the current compact COV/rectangle definitions
cannot be composed into an unconditional G1-2 bridge. The model is not an
NSR-S instance; it records a failed inference, not a refutation of a future
geometry theorem. G1-2 remains `in_progress`.

The common-rank zero-fibre area interface is now also checked in
`P2NSRSCountableCommonRankZeroFibreAreaAssembly.lean`. It removes the manual
Hausdorff-dimension field by deriving it from a common NSR-S normal rank and
accepts only the exact zero-fibre restriction/image premise. This strengthens
conditional G2-1 assembly but does not derive that premise for generic
allocation; G2-1 remains `in_progress`.

The R7 moving-head bound-only route was audited in
`R7MovingHeadDeficitBoundObstruction20260918.lean`. Its alternating bounded
sequence counterexample proves that nonnegativity plus a uniform finite bound
does not imply convergence. The existing scalar head estimates therefore do
not close the moving-head deficit limit. This is an abstract logical audit,
not an assertion about the actual deficit sequence; R7 remains
`priority_unverified`.

The latest conditional tail/source advances are also registered:
`P2G2NormalizedPosteriorTailFromEnvelope20260918.lean` combines an explicit
cellwise Gaussian envelope with physical-tail transport, while
`P3NoiseUniformWeakSourceLimit.lean` gives a dominated-convergence/division
bridge for normalized weak sources. Their missing hypotheses (general
allocated-image/chart envelope, noise-independent source majorant, a.e. source
limit, and nonzero limiting evidence) remain explicit; G2-2/G2-3 stay
`in_progress` and G3-2 stays `blocked`.

Finally, `P2PosteriorFullFiniteHeadTailReassembly20260918.lean` composes the
finite weighted BL head theorem with an explicit observable-wise vanishing-tail
transfer. It is a complete conditional head-plus-tail interface, but its head
identities and tail bound remain hypotheses supplied by the unresolved global
NSR-S geometry; G2-3 remains `in_progress`.

The owner/incidence sub-obligation was advanced by
`G1_2CanonicalAllocationOwnerIncidence20260918.lean` (evidence:
`G1_2_CANONICAL_ALLOCATION_OWNER_INCIDENCE_EVIDENCE_20260918.md`).  From the
existing disjointified near-level allocation it derives the selected literal
canonical owner label, containment of every allocated cell in its owner
source, measurable owner-incidence cells equal to the zero-fibre restriction,
and pairwise disjointness (multiplicity at most one).  This is a genuine
measurable incidence/overlap result with no `sorryAx`; it does not construct a
measurable ambient-to-base section, fixed normal-window image realization,
or summable quantitative source weight.  Consequently the G1-2 parent gate
remains `in_progress` on those remaining obligations.

The adjacent G3/G4 interfaces are now composed conditionally by
`P3G4FiniteWeakSourceDissipation.lean`: if the normalized dominated weak
source is identified with `-2 * ‖A (v n)‖²`, its limiting source is zero, and
`v n → v`, then continuity and uniqueness of limits give `A v = 0`.
The source majorant, source limit, energy identity, and operator/PDE transport
remain unproved for NSR-S, so this does not alter the `blocked` status of G3-2
or G4-1.  Evidence:
`todo/P3G4_FINITE_WEAK_SOURCE_DISSIPATION_EVIDENCE_20260918.md`.

The G2-2 tail interface was weakened further in
`P2G2NormalizedPosteriorTailFromEnvelopeSubset20260918.lean`: a named
physical tail need only be contained in the shifted union of measurable
allocation cells.  Restricted-measure monotonicity then gives normalized tail
vanishing under explicit posterior nonnegativity/integrability, so no
separately named measurable physical-base partition is needed at this
analytic layer.  This does not supply the missing NSR-S containment, local
Gaussian envelope, or allocated-to-image realization; G2-2/G2-3 remain
`in_progress`.


R7's moving-head obstruction has now been sharpened at the literal scalar
integrand level by `R7MovingHeadDeficitSplitCriterion20260918.lean` (evidence:
`R7_MOVING_HEAD_DEFICIT_SPLIT_CRITERION_EVIDENCE_20260918.md`).  The actual
finite-head loss is split exactly at `T/2`, and a kernel-checked criterion
shows that vanishing of both concrete half-integrals forces vanishing of the
full deficit along critical-root sequences.  Existing estimates prove only
boundedness of these pieces; neither half-integral limit is established, so
R7 remains `priority_unverified` and is not promoted by this conditional
bridge.

The first half is now quantitatively sharpened by
`R7MovingHeadFirstHalfExponentialBound20260918.lean` (evidence:
`R7_MOVING_HEAD_FIRST_HALF_EXPONENTIAL_BOUND_EVIDENCE_20260918.md`): its
literal loss is at most `((1+T) exp(-T/2)/2) * M`, so it vanishes whenever the
critical root scale tends to infinity.  The second-half boundary layer is
still unresolved; R7 therefore remains `priority_unverified`.

A further G2-2 audit isolates the set-level source of this missing premise.
`P2G2PhysicalTailContainmentCountermodel20260918.lean` constructs measurable,
pairwise-disjoint cells with union `{0}` and an independently named physical
tail `{1}`, proving that generic cell cover/disjointness facts do not imply
`physicalTail N ⊆ ⋃ i, cell (i + N)`.  The canonical residual-tail theorem
only identifies the finite-cell residual of the specific
`nearLevelCanonicalAllocatedCell` allocation; it does not identify an
arbitrary physical tail used by the posterior argument.  Thus G2-2 retains
its `in_progress` status pending an explicit physical-tail definition or
containment theorem, in addition to the local envelope and
allocated-to-image obligations.  Evidence:
`todo/G2_2_PHYSICAL_TAIL_CONTAINMENT_COUNTERMODEL_EVIDENCE_20260918.md`.

### 2026-09-18 — measurable owner-index section

`G1_2MeasurableAllocationOwnerIndex20260918.lean` and its canonical
NSR-S specialization add the weakest ambient-to-base incidence selector that
follows from the current allocation: a measurable first-hit map to `ℕ` on the
allocated union, with fibres exactly the Borel disjoint allocated cells.  This
is stronger than merely naming owner labels at cell indices.  It cannot be
promoted to a measurable map into `ι`, because the current API assumes only
`[Countable ι]`; nor does it provide a measurable physical-base point,
allocated-to-slice image realization, section domination, or coarea charge.
Accordingly G1-2 remains `in_progress` with its remaining geometry obligations
unchanged.

### 2026-09-18 — allocated physical-base window-image composition

`G1_2AllocatedPhysicalBaseWindowImage20260918.lean` adds a kernel-checked
NSR-S composition: the canonical physical base of an allocated rectangle is
rewritten as the actual slice image of its fixed-window tangent pullback when
an explicit physical-base image-subset certificate is supplied. This removes
an interface-level duplication but does not derive the certificate from the
promoted allocation. G1-2/G2-1 therefore remain `in_progress`.
Evidence: `todo/G1_2_ALLOCATED_PHYSICAL_BASE_WINDOW_IMAGE_EVIDENCE_20260918.md`.

### 2026-09-18 — canonical residual-tail envelope bridge

`G2_2CanonicalResidualTailEnvelopeBridge20260918.lean` specializes the
subset-tail theorem to the canonical finite-head residual tail.  The shifted
cell containment, measurability, and pairwise disjointness are now derived
from the canonical allocation.  The local Gaussian envelope, image
realization, and arbitrary physical-tail identification remain explicit
hypotheses; G2-2 stays `in_progress`.

Latest verification refresh (2026-09-18): the registered R7 full moving-head
atom and G1-2 image-interface atom bring the replay to 9478 jobs, trusted
boundary to 12541 declarations, and coverage to 346 cited / 829 closure, with
zero missing or uncovered sources. Gate statuses are unchanged: G1-2 and G2-2
remain `in_progress`; R7 remains `priority_unverified` because the theorem
retains explicit root-sequence and second-half hypotheses.

### 2026-09-18 — R7 scalar moving-head completion under explicit hypotheses

`R7MovingHeadFullDeficitDecay20260918.lean` combines the exact split, the
exponential first-half bound, and the proved `2/T` second-half estimate. It
proves the literal scalar moving-head deficit tends to zero for critical-root
sequences with the stated cutoff hypotheses, including the natural `L=n`
corollary. The physical normalizer/phase identification is still absent, so
R7 remains `priority_unverified`.
### G3-2 update (2026-09-18)

`P3TwoPointCenteredSourceObstruction20260918.lean` formally evaluates an
explicit finite-support centered source as `1/(8 ε²)` and proves failure of
any finite bound along inverse-natural noise scales.  The model is not an
NSR-S allocation instance, so this is an obstruction to the generic
majorant route only; it does not identify the actual NSR-S source.  G3-2
remains `blocked` pending an NSR-S-specific cancellation/rescaling or a
different uniform-integral argument.

Latest verification refresh (2026-09-18, after G2-3 and G3-2 additions):
FlowA replay is 9481 jobs, trusted boundary 12551 declarations, and coverage is
349 cited / 832 closure with zero missing or uncovered sources. G2-3 remains
`in_progress`; G3-2 remains `blocked`, with the new two-point model recorded as
an abstract obstruction only.

### 2026-09-18 — G2-1 directional owner/window area bridge

`G2_1DirectionalOwnerWindowAreaBridge20260918.lean` derives the allocated
zero-fibre restriction/image identity from two explicit directional witnesses:
owner-cell containment in the actual slice and actual-slice containment in the
allocated piece. The current allocation does not prove these witnesses, so
G2-1 remains `in_progress`.

### 2026-09-18 — G4 graph-closure stationary-limit atom

The abstract graph-closure and stationary-limit sub-obligations are now
kernel-checked in `G4GraphClosureStationaryLimit20260918.lean`. The actual
NSR-S source identification, dissipation identity, and operator-domain bridge
remain absent, so G4-1 remains blocked by the recorded upstream conditions.

Latest verification refresh (2026-09-18): after registering the G1-2
chart-transition atom, FlowA replay is 9483 jobs, trusted boundary 12555
declarations, and coverage is 350 cited / 834 closure with zero missing or
uncovered sources. G1-2 remains `in_progress` because the normal-window map
certificate is still an explicit premise.

Latest baseline refresh (2026-09-18): 9483 FlowA jobs, 12555 trusted
VPSP declarations, and 351 cited / 834 closure sources; missing and uncovered
counts are both zero. The additional cited source is the registered G1-2
chart-transition atom, whose map certificates remain explicit premises.

Latest verification refresh (2026-09-18): registration of the measurable
section pullback and static weak-PDE obstruction yields 9485 FlowA jobs, 12565
trusted declarations, and coverage 352 cited / 836 closure, with zero missing
or uncovered sources. The PDE obstruction is abstract only; G3-1 remains
`blocked`.

## 2026-09-18 — G3-1 static weak-PDE obstruction replay

The newly registered scalar countermodel is kernel checked. Current baseline
is 9485 FlowA jobs, 12565 trusted VPSP declarations, and 353 cited / 836
closure sources with zero missing or uncovered sources. It is explicitly an
abstract obstruction and leaves the NSR-S G3-1 gate blocked.

Latest verification refresh (2026-09-18): after registering the G1-2
nonmeasurable-selector countermodel and the previously unregistered minimal
image/conditional velocity atoms, FlowA replay is 9488 jobs, trusted boundary
12576 declarations, and coverage 354 cited / 838 closure with zero missing or
uncovered sources. These are conditional/interface results; G1-2 remains
`in_progress` and G3-1 remains `blocked`.

Coverage disposition refresh (2026-09-18): retired duplicate sources are now
explicitly excluded by the audit script. Current audit is 355 cited / 838
closure, zero missing and zero uncovered; the excluded duplicate remains
visible as a disposition record rather than trusted evidence.

Latest atom refresh (2026-09-18): `G2_2ActualResidualNearLevelTailBridge20260918.lean`
defines the literal residual near-level tail (derived near-level set minus the
finite allocated head) and proves containment in the canonical residual tail
and shifted allocated-cell union. The module builds and the trusted boundary
replays with 12580 declarations. Reverse inclusion, local envelope, and image
realization remain explicit G2-2 obligations; the gate remains `in_progress`.

### 2026-09-19 — R7 scalar exact normalizer limit and physical scale interface

The scalar critical-root chain now proves `K(n,1/2) - log(T_n) → log 4` for
explicit root/cutoff sequences. A separate exact d=1, A=1 physical scale
identity is registered. Neither result identifies the general NSR-S physical
normalizer or phase bridge; R7 remains `priority_unverified`.

Latest 2026-09-19 verification: FlowA replay 9491 jobs, trusted boundary 12584
VPSP declarations, coverage 358 cited / 841 closure, with zero missing and
uncovered sources. The new R7 scalar limit and G2-2 tail bridge remain scoped
conditional/literal results; parent gates are unchanged.

2026-09-19 R7 addition: the exact scalar physical scale bridge now composes
with the scalar critical-root limit to give a scaled d=1,A=1 physical
normalizer limit with constant `log 4`. This remains literal-model evidence;
R7 parent status is unchanged.

Latest 2026-09-19 baseline: FlowA 9492 jobs, trusted boundary 12585
VPSP declarations, coverage 359 cited / 842 closure, with zero missing or
uncovered sources. The scaled physical result remains restricted to the
literal one-dimensional model.

2026-09-19 fixed-matrix update: the exact finite-scale determinant-scaled
normalizer identity is registered and verified. It remains fixed-matrix local
evidence and does not close the general R7 matrix phase bridge. Current replay:
9493 jobs, 12598 trusted declarations, 360 cited / 843 closure, zero missing or
uncovered sources.

### 2026-09-19 G2-1 addendum — countable assembly disjointness

`G2_1CountableAssemblyDisjointnessCountermodel20260919.lean` and
`G2_1_COUNTABLE_ASSEMBLY_DISJOINTNESS_COUNTERMODEL_EVIDENCE_20260919.md`
provide a precise abstract obstruction: repeated measurable cells have
union mass `1` but countable mass sum `∞` under a Dirac measure. Therefore
pairwise-disjoint physical ownership (or bounded multiplicity correction)
is indispensable for the countable area bridge. G2-1 remains `in_progress`;
this does not assert an NSR-S counterexample or supply the missing nonlinear
Hausdorff/coarea identity.

2026-09-19 R7 moving-scale addendum: fixed invertible matrices with arbitrary
positive moving precision and centres have an exact determinant-weight branch
ratio, hence an immediate sequence limit. The result is registered and
kernel-checked, but remains finite-dimensional fixed-matrix evidence; the
general NSR-S phase and physical-normalizer bridge remain open.

### 2026-09-19 G2-2 addendum — actual-tail mass transport

`G2_2ActualTailMassTransport20260919.lean` proves that canonical residual-tail
mass decay implies literal near-level residual-tail decay by subset monotonicity
for nonnegative integrable posteriors.  This avoids any false tail equality
claim; local Gaussian envelope and allocated-to-image realization remain
unresolved, so G2-2 remains `in_progress`.

2026-09-19 G1-2/G2-1: the new scoped local-COV containment obstruction leaves
the finite intersection reassembly conditional on an explicit source-inclusion
certificate; no gate promotion.

2026-09-19 final replay addendum: `G2_2ActualTailMassTransport20260919` now
transfers canonical residual-tail decay to the literal near-level tail under
subset monotonicity, while `P2AllocatedRectangleLocalCOVContainmentObstruction`
records the independent missing source-containment premise. Both are trusted;
FlowA 9497 jobs, trusted boundary 12631 declarations, coverage 363/847, with
zero missing or uncovered. Neither result promotes G1-2 or G2-2.

2026-09-19 finite-slice addendum: the registered rectangle-refinement atom
provides exact finite disjointification and intrinsic slice-measure additivity
for an existing allocated zero-slice head. It does not provide ambient source
containment or the nonlinear image/coarea bridge. Integrated replay is 9498
FlowA jobs, 12637 trusted declarations, and 364/849 coverage with zero missing
or uncovered.

### 2026-09-19 G2-2 addendum — local-envelope actual-tail bridge

`G2_2ActualTailFromLocalGaussianEnvelope20260919.lean` proves literal
near-level residual-tail posterior decay after composing the existing local
Gaussian cell bound, intrinsic-cell summability, and one-way actual-tail
subset transport.  All localization/envelope/normalization hypotheses remain
explicit; no image realization or reverse tail equality is claimed.

2026-09-19 integrated addendum: the local Gaussian-envelope atom now transfers
canonical intrinsic-cell tail decay to the literal actual tail under explicit
localization and integrability assumptions. A separate fixed-PSD-matrix
soft-cutoff monotonicity atom is registered. Full replay is 9500 jobs,
12641 trusted declarations, 366/850 coverage, zero missing/uncovered. No parent
gate is promoted.

### 2026-09-19 G2-3 addendum — observable tail-mass obstruction

`G2_3ObservableTailMassObstruction20260919.lean` proves that eventual positive
BL-observable discrepancy rules out a zero-tail observable bound. Therefore the
observable-wise tail domination premise remains independent of scalar physical
mass decay; G2-3 stays `in_progress`.

2026-09-19 final addendum: scalar actual-tail mass decay is now explicitly
shown insufficient by itself for BL observable law/head control; the required
signed reassembly or domination premise remains separate. Final replay is
9502 jobs, 12644 trusted declarations, 368/852 coverage, zero missing and
uncovered.

### 2026-09-19 G2-3 addendum — tail-measure observable domination

`G2_3ObservableMassFromTailMeasure20260919.lean` proves the conditional
observable bound from an explicit tail-measure decomposition, with all
integrability assumptions visible. This is a usable input to BL reassembly,
not an NSR-S decomposition theorem; G2-3 remains `in_progress`.

2026-09-19 final replay addendum: an explicit tail-measure law/head
 decomposition now yields the unit-BL observable bound conditionally, while a
fixed-matrix soft-cutoff reciprocal exponential estimate was added to R7. The
actual NSR-S decomposition and general phase bridge remain open. Replay: 9504
jobs, 12647 trusted declarations, 370/854 coverage, zero missing/uncovered.

### 2026-09-19 G2-3 addendum — conditional full BL reassembly

`G2_3ConditionalBLFromTailMeasure20260919.lean` closes the analytic
finite-head plus tail-measure composition under explicit hypotheses. It is a
conditional interface only; no NSR-S tail-measure decomposition is asserted.

2026-09-19 conditional-composition addendum: finite-head BL convergence now
composes with an explicit tail-measure law decomposition and vanishing tail
mass. A fixed-matrix soft-cutoff tail-vanishing theorem was also registered.
Neither supplies the missing NSR-S decomposition or general R7 phase bridge.
Final replay: 9506 jobs, 12650 trusted declarations, 372/856 coverage, zero
missing/uncovered.

### 2026-09-19 G2-3 addendum — concrete decomposition obstruction

`G2_3ConcreteTailDecompositionObstruction20260919.lean` supplies a compact
Dirac model with zero scalar tail label and nonzero unit-BL discrepancy. It
sharpens the minimum missing G2-3 hypothesis while remaining explicitly
outside NSR-S.

2026-09-19 final addendum: a compact-interval Dirac model now formally shows
that scalar tail labels do not determine BL observable discrepancies. The R7
fixed-matrix soft branch ratio was also composed conditionally. Final replay:
9508 jobs, 12665 trusted declarations, 374/858 coverage, zero
missing/uncovered.

2026-09-19 R7 hard/soft addendum: multiplicative soft-factor convergence and
additive hard-cutoff remainder convergence now compose conditionally into the
fixed determinant branch law. This does not prove the actual NSR-S error limits.
Final replay: 9509 jobs, 12668 trusted declarations, 375/859 coverage, zero
missing/uncovered.

### 2026-09-19 G2-3 addendum — finite-tail bounded observables

`G2_3BoundedObservableFiniteTailCorollary20260919.lean` derives tail-side
integrability automatically for unit-BL tests under finite tail mass. The
actual NSR-S tail-measure and head/law contracts remain unresolved.

2026-09-19 final addendum: finite tail measures now discharge the test/norm/
constant integrability side conditions of the conditional BL interface. The
candidate audits found no new clean unregistered proof; FrozenGram remains
retired. Final replay: 9510 jobs, 12671 trusted declarations, 376/860 coverage,
zero missing/uncovered.

### 2026-09-19 G2-3 addendum — minimal finite-tail interface

`G2_3MinimalFiniteTailObservableInterface20260919.lean` records the minimal
fixed-test analytic contract for observable domination: finite tail mass,
measure decomposition, and law/head test integrability. No NSR-S tail
measure is constructed by this theorem.

2026-09-19 G2-3 addendum: observable control now has a minimal finite-tail
interface, reducing the required hypotheses to eventual law/head/tail
identity, finite tail mass, and law/head test integrability. Final replay:
9511 jobs, 12672 trusted declarations, 377/861 coverage, zero
missing/uncovered.

### 2026-09-19 G2-3 addendum — minimal conditional BL reassembly

`G2_3MinimalConditionalBLReassembly20260919.lean` composes finite-head limits
with the minimal tail-measure contract. This is conditional evidence only;
NSR-S still lacks the actual decomposition and integrability proof.

2026-09-19 G2-3 final addendum: the conditional BL interface is reduced to
finite-head convergence, eventual law/head/tail identity, eventual per-test
tail finiteness, law/head test integrability, and vanishing total tail mass.
Final replay: 9512 jobs, 12673 trusted declarations, 378/862 coverage, zero
missing/uncovered.

2026-09-19 R7 addendum: the quantitative matrix soft-cutoff chain now includes
a direct (non-squared) vanishing limit for fixed positive-definite matrices in
positive dimension. It does not identify the nonlinear NSR-S phase. Final
replay: 9513 jobs, 12675 trusted declarations, 379/863 coverage, zero
missing/uncovered.

### 2026-09-19 G2-3 addendum — tail construction from head domination

`G2_3TailMeasureFromHeadDomination20260919.lean` formalizes the exact
measure-theoretic sufficient condition for a tail decomposition. It is a
conditional bridge only; the NSR-S finite-head domination proof is unresolved.

2026-09-19 G2-3 decomposition addendum: finite head domination now yields a
canonical nonnegative tail measure and exact law=head+tail identity. The
required domination remains an NSR-S obligation. Final replay: 9514 jobs,
12676 trusted declarations, 380/864 coverage, zero missing/uncovered.

### 2026-09-19 G2-3 addendum — tail-mass normalization

`G2_3TailMassNormalizationBridge20260919.lean` records the exact mass
remainder identity for a dominated finite head and probability law. It is
conditional evidence only; no NSR-S domination result is claimed.

2026-09-19 final addendum: finite-head domination now yields exact tail-mass
normalization, and fixed inverse-Gram matrices have an explicit determinant
cutoff decay bound. Neither result supplies the missing NSR-S domination or
nonlinear phase bridge. Final replay: 9516 jobs, 12679 trusted declarations,
382/866 coverage, zero missing/uncovered.

### 2026-09-19 G2-3 addendum — exact tail criterion

`G2_3TailDecompositionIffHeadDomination20260919.lean` proves the exact iff
between finite-head domination and existence of a tail measure decomposing law.
This sharpens, but does not solve, the NSR-S domination gap.

### 2026-09-19 current-source replay and 00→05 reconciliation

The repository-root replay was rerun after the latest registrations:

```text
lake build FlowAArchitectureProofs
Build completed successfully (9559 jobs)

lake env lean scripts/NSRTrustedBoundary.lean
NSR transitive trusted boundary checked 12792 VPSP declarations

python3 scripts/NSRAuditCoverage.py \
  --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260919.json
NSR audit coverage: 425 cited Lean sources, 909 local sources in import closure,
0 missing, 0 uncovered

git diff --check
passed
```

This replay confirms registration and evidence closure for the current 00→05
ledger. It does not promote any parent gate: G1-2, G2-1, G2-2, and G2-3 remain
`in_progress`; G3-1, G3-2, and G4-1 remain `blocked` by their recorded
upstream/model-specific obligations; R4 and R7 remain `priority_unverified`.
The latest conditional atoms (including the exact G2-3 tail criterion,
three-channel G1-2 error interface, escaped-sign ratio identity, and R4
midpoint partition) are evidence entries only and retain their explicit
hypotheses.

## 2026-09-19 authoritative replay refresh

The earlier 9470--9516 job/declaration figures in this historical reconciliation
are retained as dated intermediate replays.  The authoritative current-source
replay after all registered 2026-09-19 atoms is:

```text
lake build FlowAArchitectureProofs                 # 9559 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean      # 12792 declarations, exit 0
python3 scripts/NSRAuditCoverage.py                # 425 cited / 909 closure, 0 missing, 0 uncovered
git diff --check                                  # passed
```

The replay updates verification scope only. Gate dispositions are unchanged:
G1-2, G2-1, G2-2, and G2-3 remain `in_progress`; G3-1, G3-2, and G4-1 remain
`blocked`; R4 and R7 remain `priority_unverified`. The newly materialized
finite-area and R7 evidence records are linked by the execution ledger; no
conditional atom is promoted to an unconditional NSR-S theorem.

### 2026-09-19 final replay refresh after R4/R7 atoms

After registering the R7 perturbation bound, R4 Gaussian branch identity, and
R4 weighted Gaussian lower-mass atom, the repository-root replay completed:

```text
lake build FlowAArchitectureProofs                         9562 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean             12799 declarations, exit 0
NSRAuditCoverage.py --output ..._final2.json               428 cited / 912 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

These counts are registration and reproducibility evidence only. G1-2,
G2-1, G2-2, G2-3 remain `in_progress`; G3-1, G3-2, G4-1 remain `blocked`; R4
and R7 remain `priority_unverified`.

### 2026-09-19 authoritative replay after final R4/R7 extensions

The final registered tree now replays as:

```text
lake build FlowAArchitectureProofs                         9564 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean             12810 declarations, exit 0
NSRAuditCoverage.py --output ..._final3.json               430 cited / 914 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

The R4 normalization sandwich and R7 determinant-weight composition remain
fixed-scale/conditional atoms. Parent and priority statuses are unchanged.

### 2026-09-19 — R7 transformed-density composition registration

`R7FixedMatrixTransformedDensityIdentity20260919.lean` is now registered in
Lake and `scripts/NSRTrustedBoundary.lean`. It proves a pointwise Gram-energy
composition, its Gaussian-density lift, and the determinant-weighted form
under explicit invertibility hypotheses. Focused and full replays pass with
no `sorryAx`; this finite algebraic atom does not alter the R7
`priority_unverified` disposition.

### 2026-09-19 latest replay after transformed-density and half-space mass atoms

The latest registered tree was replayed successfully:

```text
lake build FlowAArchitectureProofs                         9566 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean             12818 declarations, exit 0
NSRAuditCoverage.py --output ..._final4.json               432 cited / 916 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

The new R7 transformed-density identity and R4 half-space Gaussian mass
assembly remain exact local/fixed-scale evidence; parent statuses remain
unchanged.

### 2026-09-19 — R7 scalar-rescaling density registration

`R7FixedMatrixScalarRescalingDensity20260919.lean` is registered in Lake and
trusted boundary. It proves exact quadratic matrix scaling and the induced
precision-rescaled density identity. The atom is finite and pointwise, with no
moving-scale, posterior, or asymptotic claim; R7 remains `priority_unverified`.

### 2026-09-19 final replay after scalar-rescaling and mass-ratio atoms

The latest registered tree replays as:

```text
lake build FlowAArchitectureProofs                         9568 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean             12828 declarations, exit 0
NSRAuditCoverage.py --output ..._final5.json               434 cited / 918 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

The R7 scalar-rescaling and R4 mass-ratio atoms remain local/fixed-scale
results; no parent or priority gate is promoted.

### 2026-09-19 — R7 Jacobian-compensated normalizer registration

`R7FixedMatrixJacobianCompensatedNormalizer20260919.lean` is registered in
Lake and the transitive trusted boundary. It proves exact determinant
(Jacobian) compensation for the fixed affine Gaussian normalizer and its
precision-scaled universal mass. The local proof is kernel checked without
`sorryAx`; this does not promote R7 beyond `priority_unverified`.

Latest replay:

```text
lake build FlowAArchitectureProofs                         9569 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean             12839 declarations, exit 0
NSRAuditCoverage.py --output ..._20260919.json             435 cited / 920 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

### 2026-09-19 — R4 normalized Voronoi half-space registration

`R4CoalescingVoronoiGaussianNormalizedHalfspaceAtom20260919.lean` is now
registered in Lake and the transitive trusted boundary. It proves the exact
sum-to-one identity for the literal normalized left/right Voronoi half-space
masses under positive floor/cap contact hypotheses. This is fixed-scale local
probability evidence only; R4 remains `priority_unverified`.

Latest focused boundary/audit replay:

```text
lake env lean scripts/NSRTrustedBoundary.lean             12840 declarations, exit 0
NSRAuditCoverage.py --output ..._20260919.json             436 cited / 920 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

### 2026-09-19 final repaired-atom replay

After repairing and registering the Jacobian-compensated R7 normalizer and
normalized R4 half-space mass atom, the final replay is:

```text
lake build FlowAArchitectureProofs                         9570 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean             12840 declarations, exit 0
NSRAuditCoverage.py --output ..._final6.json               436 cited / 920 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

The earlier unregistered-candidate note now records both candidates as
repaired and passed. Parent gate and priority statuses remain unchanged.

### 2026-09-19 post-registration audit refresh

The repaired Jacobian-compensated R7 normalizer and normalized Voronoi R4
half-space atom are now in the Lake manifest and trusted boundary. A fresh
repository-root replay reports 9570 FlowA jobs, 12840 trusted declarations,
and 436 cited versus 920 local sources with zero missing or uncovered. The
results are fixed-scale conditional interfaces only; parent gates and priority
statuses are unchanged.

## 2026-09-19 — R7 compensated scalar covariance

The registered `R7FixedMatrixJacobianCompensatedScaling20260919.lean` atom
adds an exact pointwise scalar covariance law for the Jacobian-compensated
fixed-matrix kernel. It is independently kernel-checked with no `sorryAx` and
is evidence for the local R7 DAG only; no parent gate or priority status is
upgraded.

### 2026-09-19 — R4 normalized window-probability bridge

`R4BranchAdaptedNormalizedWindowProbabilityAtom20260919.lean` is now
registered in Lake and the trusted boundary. It proves exact normalized
window-mass/unnormalized-ratio identity and the explicit `2*M/μ` bound under
positive contact floor/cap assumptions. This is fixed-scale conditional
probability evidence; R4 remains `priority_unverified`.

### 2026-09-19 final Jacobian-scaling replay

After registering the R7 Jacobian-compensated scaling atom and the latest R4
normalized-window probability atom, the replay completed:

```text
lake build FlowAArchitectureProofs                         9572 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean             12843 declarations, exit 0
NSRAuditCoverage.py --output ..._final7.json               438 cited / 922 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

These remain fixed-scale/local atoms; no parent gate or priority status changes.

### 2026-09-19 — R7 integrated Jacobian-compensated scaling

The new registered atom `R7FixedMatrixJacobianCompensatedIntegralScaling20260919.lean`
proves exact Bochner-integrated covariance under scalar matrix rescaling and a
precision-scaled universal mass corollary for invertible fixed matrices. It is
local fixed-scale evidence only; R7 remains `priority_unverified` and no
moving-matrix NSR-S bridge is inferred.

### 2026-09-19 — R4 normalized partition evidence

The fixed-scale normalized branch-window partition atom is now registered and
focused-checked.  It strengthens local probability bookkeeping only; it does
not close the general NSR-S bridge or upgrade R4 priority.

### 2026-09-19 final compensated-integral/partition replay

After registering the R7 compensated-integral scaling and R4 normalized
partition atoms, the final replay completed:

```text
lake build FlowAArchitectureProofs                         9574 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean             12847 declarations, exit 0
NSRAuditCoverage.py --output ..._final8.json               440 cited / 924 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

These exact fixed-scale atoms do not change any parent gate or priority status.

### 2026-09-21 trusted-boundary import normalization and replay

A post-parallel audit removed 845 duplicate imports from
`scripts/NSRTrustedBoundary.lean` and repaired one malformed doubled `import`
token. Every unique imported module was retained. The fully replayed tree is:

```text
lake build FlowAArchitectureProofs                         9576 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean             12857 declarations, exit 0
NSRAuditCoverage.py --output ...20260921_final.json        440 cited / 926 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

This is trusted-boundary maintenance and registration evidence only. Parent
statuses remain unchanged.

### 2026-09-21 residual trusted-boundary/evidence-path audit

The audit removed one residual duplicate trusted-boundary import, leaving one
instance of every imported module.  It also added explicit evidence records
for `R7FixedMatrixJacobianCompensatedComposition20260919.lean` and
`R4BranchAdaptedNormalizedConditionalRatioAtom20260919.lean`.  Both are
registered and only prove fixed-matrix/fixed-scale conditional identities.
The 00→05 dispositions are unchanged: G1-2/G2-1/G2-2/G2-3 `in_progress`,
G3-1/G3-2/G4-1 `blocked`, and R4/R7 `priority_unverified`.

### 2026-09-21 — R7 compensated fixed-matrix precision transport

`R7FixedMatrixJacobianCompensatedPrecisionTransport20260921.lean` is
registered in the Lake target and trusted boundary. It establishes exact
fixed-branch transport between precisions `s` and `s*r^2`, retaining all
positive-precision, nonzero-scaling, and determinant hypotheses. This provides
local normalizer algebra, not the missing general NSR-S matrix-field bridge or
an asymptotic result; R7 therefore remains `priority_unverified`.

### 2026-09-21 — R4 conditional composition reconciliation

`R4BranchAdaptedNormalizedConditionalCompositionAtom20260921.lean` is
registered in Lake and the trusted boundary, with its focused-check evidence
at `todo/R4_NORMALIZED_CONDITIONAL_BRANCH_COMPOSITION_EVIDENCE_20260921.md`.
It is only the fixed-scale conditional branch-mass composition identity stated
there; it neither supplies a moving-scale asymptotic nor changes R4's
`priority_unverified` disposition.  The 00→05 parent dispositions remain
G1-2/G2-1/G2-2/G2-3 `in_progress`, G3-1/G3-2/G4-1 `blocked`, and R4/R7
`priority_unverified`.

### 2026-09-21 — R4 fixed-scale conditional branch composition

`R4BranchAdaptedNormalizedConditionalCompositionAtom20260921.lean` is
registered with a scope-limited evidence record. It proves the exact
mass-weighted conditional composition formula through two disjoint,
positive-mass normalized branch windows. This is useful local probability
bookkeeping, but it neither produces an NSR-S branch decomposition nor a
moving-scale limit. R4 remains `priority_unverified`.

### 2026-09-21 precision-transport/conditional-composition replay

After registering the R7 precision transport and R4 conditional branch
composition atoms, the independently replayed current tree is:

```text
lake build FlowAArchitectureProofs                         9578 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean             12868 declarations, exit 0
NSRAuditCoverage.py --output ..._final10.json              444 cited / 928 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

The clean import list has 850 unique imports. This checks registration and
proof terms only; all parent and priority statuses remain unchanged.

### 2026-09-21 — R7 common-precision compensated branch fairness

`R7FixedMatrixJacobianCompensatedBranchFairness20260921.lean` is registered
in the Lake target and trusted boundary, with focused evidence at
`todo/R7_FIXED_MATRIX_JACOBIAN_COMPENSATED_BRANCH_FAIRNESS_EVIDENCE_20260921.md`.
It proves only fixed-matrix common-precision compensated mass equality and its
exact normalized `1 / 2` consequence. It does not bridge those literal
branches to NSR-S, so R7 remains `priority_unverified` and the 00→05 parent
dispositions are unchanged.

## 2026-09-21 — R4 normalized conditional partition

Registered `R4BranchAdaptedNormalizedConditionalPartitionAtom20260921.lean`.
For a measurable positive-mass conditioning window, it proves the exact
conditional good/bad decomposition `P(s | t) + P(t \ s | t) = 1` for the
literal normalized weighted-nearest-Gaussian density. Focused Lean replay and
`#print axioms` have no `sorryAx`; evidence:
`todo/R4_NORMALIZED_CONDITIONAL_PARTITION_EVIDENCE_20260921.md`. This is
fixed-scale local bookkeeping only, so R4 remains `priority_unverified`; it
does not identify an NSR-S branch partition or a moving-scale limit.


### 2026-09-21 — R7 normalized compensated-density rescaling

`R7FixedMatrixNormalizedDensityRescaling20260921.lean` is registered in the
Lake target and trusted boundary, with focused evidence at
`todo/R7_FIXED_MATRIX_NORMALIZED_DENSITY_RESCALING_EVIDENCE_20260921.md`. It
proves only an exact fixed finite-dimensional, positive-precision pointwise
rescaling identity after Jacobian-compensated normalization. It does not yet
supply node 5's full joint density or any normalizer/TV trichotomy. R7 remains
`priority_unverified`; G1-2/G2-1/G2-2/G2-3 remain `in_progress`, while
G3-1/G3-2/G4-1 remain `blocked`.

### 2026-09-21 — R7 matrix soft-cutoff bridge reconciliation

The earlier R7 general-matrix evidence page's B1 label was stale: the existing
`R7MatrixPhaseManuscriptBridge.lean` already names and proves both literal
fixed-invertible-matrix equation-(50) bounds, including the positive-side
`D_A(s) ≤ |det A| exp(-d*s/2)` conversion.  Focused Lean replay confirms no
`sorryAx`.  This corrects evidence status only; it adds no integral,
asymptotic, probability, TV, NSR-S, novelty, or priority conclusion.  R7
therefore remains `priority_unverified`, and all 00→05 parent dispositions
are unchanged.

## 2026-09-21 — R7 normal-coordinate expectation atom; no Node 5 joint-law upgrade

`R7FixedMatrixNormalCoordinateExpectation20260921.lean` is registered in the
Lake target and trusted boundary.  It proves a fixed-matrix, fixed-centre,
positive-precision continuous-test COV identity: the affine normal coordinate
under the normalized Jacobian-compensated density has the standard precision
Gaussian expectation.  The atom has focused kernel evidence with no
`sorryAx`, at
`todo/R7_FIXED_MATRIX_NORMAL_COORDINATE_EXPECTATION_EVIDENCE_20260921.md`.

It does not define or prove the claimed joint `(X,W)` density.  The product
reference/tilted measure, phase map, normalizer, and pushforward APIs needed
to state that law are absent and are recorded as a concrete Node 5 blocker.
Accordingly no R7 priority or 00→05 parent disposition changes.

## 2026-09-21 — R4 global relative-moment source reconciliation

The current eight-page R4 manuscript contains its scoped conventional global
relative-moment theorem, including the `(MR) -> (Erel) -> (TVrel)` chain.
`R4_GLOBAL_RELATIVE_MOMENT_MANUSCRIPT_INTEGRATION_AUDIT_20260921.md` confirms
current source, two-pass PDF reproducibility, and the exact global-Holder/
coalescing-path limits. The integral estimates remain outside the registered
Lean boundary; this is not a general NSR-S theorem or a priority result. R4
therefore remains `priority_unverified`, with all 00--05 parent dispositions
unchanged.

### 2026-09-21 — G1-2 measurable-section gluing refinement

`G1_2CountableMeasurableSectionGluing20260921.lean` closes only the countable
**gluing** step: after each disjoint Borel allocated cell is assigned an
explicitly supplied map that is measurable on the whole allocated union, with
the required graph relation assumed on that cell, the existing measurable
first-hit owner index selects one measurable glued map and preserves the local
graph relation.  It does not prove that maps initially defined only on cells
have measurable extensions to the union.  It leaves construction of the local
sections, allocated-to-slice image realization, normal-window compatibility,
and any summable quantitative charge open.  It does not weaken the existing
selector countermodel, whose data lack these additional local-section
hypotheses. Accordingly G1-2 and G2-1 remain `in_progress`.

### 2026-09-21 — G1-2 allocated local-section to G2-1 area interface

`G1_2AllocatedLocalSectionImageRealization20260921.lean` is registered with
focused evidence at `G1_2_ALLOCATED_LOCAL_SECTION_IMAGE_REALIZATION_EVIDENCE_20260921.md`.
It turns a single measurable allocated piece plus explicit fibre-purity,
two-sided local-section, and fixed common-window/chart certificates into the
exact slice-image, Borel-pullback, owned-base, and normal-Gram Hausdorff-area
interface. It does not derive any listed certificate from allocation; G1-2
and G2-1 therefore remain `in_progress`.

### 2026-09-21 — G2-1 section-gluing / area composition audit

`G2_1_SECTION_GLUING_AREA_BRIDGE_AUDIT_20260921.md` confirms that the
countable variable-chart zero-fibre-restriction assembly is already the valid
physical-base area composition.  The G1-2 glued measurable section has only
an arbitrary measurable codomain and graph-relation transport, so it does not
supply the actual-zero-slice image equality required by that assembly.
The next live theorem must derive allocated-zero-fibre-to-actual-slice image
realization and its Borel local-window data.  G1-2/G2-1 remain `in_progress`.

## 2026-09-21 — G1-2 fixed-source actual-zero-slice section graph

Registered `G1_2FixedSourceLocalActualSection20260921.lean` with evidence
`G1_2_FIXED_SOURCE_LOCAL_ACTUAL_SECTION_EVIDENCE_20260921.md`.  For a Borel
ambient set already certified inside one owned fixed-source tangent-ball
actual-slice image, it constructs a Borel tangent cell with the two directed
actual-zero-slice graph relations, common-coordinate-window containment, and
the existing normal-Gram Hausdorff identity.  The source-side image certificate
is retained explicitly: this does not construct the required allocated-piece
zero-fibre-to-slice-image containment.  G1-2 and G2-1 remain `in_progress`.


### 2026-09-21 — G1-2 forward actual-slice certificate boundary

`G1_2AllocatedForwardSliceForcesFibrePurity20260921.lean` is registered with
focused evidence at `G1_2_FORWARD_SLICE_FIBRE_PURITY_EVIDENCE_20260921.md`.
It proves that an explicitly supplied forward inclusion from an allocated
rectangle piece into a local actual-zero-slice image forces fibre purity,
because that local image already lies in the literal zero fibre; an explicitly
supplied reverse normal-window inclusion then gives exact whole-piece image
equality.  The existing owner-incidence countermodel still rules out deriving
this forward inclusion, or fibre purity, from allocation alone.  No general
NSR-S allocation-to-slice theorem has been obtained; G1-2/G2-1 remain
`in_progress` and all other gate dispositions are unchanged.

## 2026-09-21 — G1-2 → G2-1 countable two-sided local-section composition

Registered `G2_1CountableLocalSectionCertificateComposition20260921.lean`,
with evidence `G2_1_COUNTABLE_LOCAL_SECTION_CERTIFICATE_COMPOSITION_EVIDENCE_20260921.md`.
For a Borel, common-normal-rank countable allocated family, supplied bounded
Borel tangent cells and the two actual-zero-slice image inclusions now yield
the exact canonical-physical-base normal-Gram Hausdorff-area sum.  The proof
derives each allocated piece's fibre purity from its forward slice inclusion
and derives the needed physical-base/image equality internally, so callers no
longer state either as a raw premise.  The image inclusions remain explicit
geometric certificates.  The stronger single-piece pullback theorem cannot
directly serve arbitrary tangent cells because its image is a window-preimage
intersection, not the caller cell; this distinction is documented in the
evidence.  No general allocation-to-slice or coarea theorem follows. G1-2
and G2-1 remain `in_progress`.


### 2026-09-21 — G1-2 source/common-window refinement blocker

The audit
`G1_2_ZERO_RESTRICTION_SOURCE_COMMON_WINDOW_BLOCKER_AUDIT_20260921.md`
verifies that the existing rectangle zero-fibre restriction can be decomposed
by owner allocation cells, but it cannot be promoted to fixed-source actual
slice images.  The reciprocal-grid COV source and the Euclidean
actual-slice common window have independent radii; their required containment
and zero-normal coordinate reconstruction are absent.  A valid replacement
must refine by source/common-window intersections and independently prove a
countable refined cover of `zeroFibre`.  Thus this is a concrete G1-2/G2-1
open obligation, not a general allocation-to-slice result.  G1-2 and G2-1
remain `in_progress`; all other parent dispositions are unchanged.


## 2026-09-21 — G1-2 forward-image derivation reconciliation

The current allocation definition cannot yield a forward actual-zero-slice image certificate. Whole ambient allocated pieces may include off-fibre normal points; their inclusion in a fibre-valued local slice image is excluded by the checked least-index obstruction. The valid remaining route first restricts to `allocatedPiece ∩ zeroFibre` and then needs a separately proved common cylindrical-window containment in one fixed-source actual-slice image. The existing fixed-source graph-and-area theorem consumes, but does not derive, that containment. Accordingly G1-2 and G2-1 remain `in_progress`; no parent 00→05 gate is promoted.

## 2026-09-21 — G1-2 refined source/window countable-cover atom

`G1_2RefinedSourceWindowCover20260921.lean` now verifies the topological
half of the source/common-window replacement route: whenever each literal
zero-fibre centre is supplied an ambient-open common-window neighbourhood,
its intersection with the reciprocal-grid COV source contains a positive
ambient ball and has a countable Lindelöf subcover of the full zero fibre.
This does not derive the ambient neighbourhood from the existing compact
Euclidean coordinate window, nor any zero-normal reconstruction or
allocated-piece image equality.  G1-2 and G2-1 remain `in_progress`.

## 2026-09-21 — G1-2 refined source/window global allocation reconciliation

`G1_2RefinedSourceWindowCountableAllocation20260921.lean` now connects the
conditional refined local neighbourhood family to the existing countable
allocation infrastructure.  Assuming, explicitly, that every literal
zero-fibre point has an ambient-open `commonWindow` containing that point, it
constructs a countable Borel pairwise-disjoint least-index allocation covering
`zeroFibre`, with each cell contained in its chosen refined source/window
parent.  This settles only the Lindelöf/enumeration/disjointification layer.
It does not obtain the open local neighbourhoods from the NSR-S source/window
APIs, and no actual-slice image, normal-coordinate reconstruction, coarea, or
parent 00→05 gate is promoted.  G1-2/G2-1 remain `in_progress`.

## 2026-09-21 — G1-2 owned coordinate-window ambient germ

`G1_2CommonWindowAmbientNeighborhood20260921.lean` closes the previously
identified *local* coordinate-to-ambient interface: an owned centre has a
positive ambient ball in the COV source whose chart image lies in the interior
of its fixed-source common coordinate window, and every literal zero-fibre
point in that ball is an `actualZeroSlice` value on the closed window.  This
is not a reconstruction of the current allocation into such balls and gives
no countable/Borel global refinement; G1-2/G2-1 remain `in_progress`.

## 2026-09-21 — G1-2 ambient refined-allocation reconciliation

`G1_2AmbientRefinedAllocationActualSlice20260921.lean` is registered.  It
combines the owner-selected local ambient zero-fibre slice germ with the
refined countable allocation theorem, producing a countable Borel,
pairwise-disjoint ambient allocation covering the literal zero fibre.  The
checked per-cell statement is only
`cell ∩ zeroFibre ⊆ actualZeroSlice(center) '' coordinateBall`; every cell is
also within its centre's chart source.  This resolves the local-to-global
cover/enumeration composition, but intentionally does not claim an ambient
cell is a slice image, nor any reverse image inclusion, tangent measurability,
area assembly, old-allocation transport, or parent gate closure.  G1-2/G2-1
remain `in_progress`.

## 2026-09-21 — G1-2 ambient zero-fibre ball local section and area

Registered `G1_2AmbientBallLocalActualSection20260921.lean` with evidence
`G1_2_AMBIENT_BALL_LOCAL_ACTUAL_SECTION_EVIDENCE_20260921.md`.  At one owned
clean-stratum centre it chooses an ambient open ball whose literal
`ball ∩ zeroFibre` is Borel and is exactly represented by a measurable
frozen-normal actual-slice cell, with coordinate closed-ball containment and
the established normal-Gram Hausdorff area identity.  The proof separately
shrinks the ambient radius for chart source, common coordinate closed ball,
and the tangent area ball.  This is not a theorem about refined or allocated
cells: it supplies neither their reverse image inclusion nor any countable
or global area conclusion.  G1-2 and G2-1 remain `in_progress`.

## 2026-09-21 — G1-2 ambient-ball Borel-restriction certificate

Registered `G1_2AmbientBallRestrictedLocalActualSection20260921.lean` with
`G1_2_AMBIENT_BALL_RESTRICTED_LOCAL_ACTUAL_SECTION_EVIDENCE_20260921.md`.
For one owned centre, every Borel subset of its certified `ball ∩ zeroFibre`
now has a measurable frozen-normal cell with two-sided `actualZeroSlice`
image realization and the normal-Gram Hausdorff-area identity.  This is the
local restriction theorem needed by the refined ambient cells.  It does not
identify those cells with `nearLevelAllocatedRectanglePiece`; existing G2-1
assembly therefore has a genuine allocation/physical-base type mismatch and
is not invoked or upgraded.  G1-2 and G2-1 remain `in_progress`.

### 2026-09-21 refined conditional global-area route

`P2NSRSCountableTangentBallAreaReassembly20260921.lean` closes the refined
route under its explicit constant tangent-kernel dimension hypothesis.  The
old allocation interface is not used.  Since that dimension condition is not
yet derived for the entire NSR-S zero fibre, G1-2 and G2-1 remain
`in_progress`.

## 2026-09-21 G2→G4 hard-proof reconciliation

The refined G2-1 route now proves an exact actual-slice normal-Gram area sum
on every nonempty Borel normal-rank fibre piece.  It does not provide a
mixed-dimensional single Hausdorff measure.  G2-2 now has refined COV source
entry and, under an explicit inverse-C¹ window, actual-cell COV transport;
the general normal-tube envelope and charge comparison remain unproved.
G2-3 now handles moving evidence normalizers and uniform-tail BL composition,
but lacks the relative NSR-S tail/evidence estimate and finite-head inputs.

G3-1/G3-2 have conditional small-noise weak-velocity and centered-energy
source limits.  The missing uniform majorant, a.e. source/pairing limit,
nonzero evidence and interval pairing convergence remain upstream blockers.
G4-1 now has both integrated AE-kernel and unbounded closed-graph asymptotic
kernel endpoints; no NSR-S operator/domain/energy/graph realization follows.
All parent statuses therefore remain unchanged.

### 2026-09-23 G2-2 coordinate/charge addendum

The registered coordinate-identification atom removes only a set-level
representation mismatch: it does not prove a product-measure pushforward or
Jacobian-density equality.  The registered area-to-slice-charge atom converts
an already identified actual slice into charge only under literal containment,
matching dimension, and a supplied density floor.  These are genuine local
interfaces, not NSR-S derivations; G2-2 remains `in_progress` on the stated
measure and geometric certificates.

### 2026-09-23 G2-2 refined product-measure transport addendum

`G2_2RefinedEuclideanProductMeasureTransport20260923.lean` supplies the
correct conditional composition from physical refined-cell COV to a canonical
normal×tangent product integral.  Restricted pushforward-measure equality and
on-cell density compatibility remain explicit caller obligations.  No NSR-S
allocation result derives them, so this does not close the product transport,
normal-cylinder, envelope, base-charge, or global-tail gate; G2-2 remains
`in_progress`.

### 2026-09-23 R7 critical log-tail endpoint reconciliation

The registered scalar endpoint composition gives simultaneous convergence of
the exactly rescaled scalar physical normalizer and the equation-(49)
post-root tail along supplied selected critical roots.  Its TV statement is
conditional on a caller proving nonnegative physical TV error bounded by that
scalar tail.  The current R7 chain does not identify a posterior pair of
measures, its coordinate map, or this domination inequality.  Thus this is a
checked conditional scalar interface only: R7 remains `priority_unverified`,
and no 00--05 parent status changes.

### 2026-09-23 G2-2 refined canonical-slice intersection reconciliation

The registered intersection atom resolves a set-theoretic bookkeeping gap only:
a refined local cell's literal zero-fibre part can be partitioned by its
intersections with the canonical allocated stratum slices, and labels agree on
nonempty intersections.  Since every relevant equality retains
`∩ zeroFibre`, it neither puts the whole refined cell nor a whole local slice
into one canonical allocation child.  No measure, COV, normal-product,
envelope, base-charge, or NSR-S tail premise is supplied; G2-2 remains
`in_progress`.

### 2026-09-23 R7 physical-posterior coordinate-TV reconciliation

`R7PhysicalPosteriorCoordinateTVBridge20260923.lean` makes the final algebraic
TV step available under an exact physical-coordinate L1 transport identity.
The identity is a caller premise:
`∫ |posterior_n-candidate_n| dmu = 2 * postRootTailMass(n,T) / Z_n`.
It still requires a defined physical posterior/candidate pair, a measurable
coordinate map, its Jacobian/Radon--Nikodym transport formula, an a.e.
head/tail partition, and physical-kernel/normalizer identification.  Set-level
coordinate correspondence or scalar tail decay supplies none of these.  The
registered atom changes no 00--05 gate: R7 remains `priority_unverified` and
its physical posterior-TV endpoint remains conditional.

### 2026-09-23 G2-2 local intrinsic-density-floor reconciliation

The registered `G2_2LocalIntrinsicGqDensityFloor20260923.lean` closes the
narrow positivity sub-obligation for a literal-stratum anchor: the full
closed-grid density dominates Gaussian-over-normal-Gram everywhere with
positive Gram, and hence has a positive ENNReal lower floor in some
fixed-normal-rank **relative** neighbourhood of that anchor. This does not
make the Borel closed-grid selectors continuous, does not make a refined
zero-fibre/canonical intersection rank-pure or locally contained, and does
not provide canonical-slice containment, a Hausdorff-area identity, or a
product/normal-coordinate mass transport. It cannot by itself instantiate
`P2NSRSCanonicalSliceChargeAreaLowerBound20260921`; the named containment and
area hypotheses remain open. G2-2 remains `in_progress`.

### 2026-09-23 G2-2 linear pushforward reconciliation

The new registered falsification atom separates the two linear legs exactly.
`WithLp.ofLp` transports a Borel restricted volume to the restriction on its
image, but the preceding rank-selected derivative equivalence is not thereby
volume preserving.  The checked scalar map `x ↦ 2x` falsifies the inference
from linear bijectivity/set equality to unweighted volume pushforward.  Hence
the conditional product-measure composition still requires a
Jacobian-adjusted full transport or normalized measures; neither
`hpushforward` nor any normal-cylinder, envelope, base-charge, or NSR-S tail
premise has been obtained.  G2-2 remains `in_progress`.

### 2026-09-23 G2-2 fixed-anchor local slice-charge reconciliation

`G2_2FixedRankLocalSliceChargeComposition20260923.lean` now eliminates only
the formal handoff among three existing conditional interfaces. Its exact
nonempty local/canonical zero-fibre intersection yields the allocation-label
agreement and canonical-slice containment needed by the charge theorem.
Containment in the returned local floor set, dimension agreement, and the
Hausdorff-area identity remain caller premises. A relative rank-locus
neighbourhood alone does not establish those facts for a separately produced
slice. The result supplies no Jacobian/pushforward, product decomposition,
cylinder, envelope, physical-mass, or tail interface. G2-2 remains
`in_progress`.

### 2026-09-23 R7 weighted physical-coordinate L1 transport reconciliation

`R7PhysicalCoordinateL1MapTransport20260923.lean` refines the prior final-TV
interface by proving the physical `L1` equality from a map of a coordinate
reference measure and an a.e. coordinate error formula.  Its weighted form
requires the literal measure equation
`Measure.map Xi (kappa.withDensity coordinateWeight) = mu`; this is the
precise location of the nonlinear Jacobian/Radon--Nikodym calculation.  The
result also retains an explicit coordinate-tail integral equality before it
can invoke the scalar R7 endpoint.  It does not instantiate any of these
hypotheses for the R7 posterior, does not resolve multibranch overlap, and
does not establish probability-law status.  Consequently no physical
posterior-TV result or 00--05 gate change is licensed: R7 remains
`priority_unverified`.

### 2026-09-23 G2-2 Jacobian-weighted transport reconciliation

The registered `G2_2JacobianWeightedLinearTransport20260923.lean` proves the
correct full-dimensional restricted COV statement on one fixed ambient type:
the source measure is weighted by the literal `|det e|`.  Across differently
typed coordinate spaces it proves only transport into the calibrated measure
`Measure.map e volume`; replacing that measure with a chosen
normal×tangent product remains an explicit calibration equality.  Therefore
it neither reverses the scalar non-unit-Jacobian falsification nor supplies
the `hpushforward` premise of the refined product-mass composition.  The
frozen normal determinant/Radon--Nikodym identification remains the earliest
measure-level G2-2 boundary, and G2-2 stays `in_progress`.

### 2026-09-23 R7 concrete map-instantiation reconciliation

The concrete-map audit
`R7_CONCRETE_MAP_INSTANTIATION_AUDIT_20260923.md` finds no existing R7 module
that instantiates the registered physical-coordinate `L1` transport interface.
Fixed-matrix COV/translation results are continuous-test integral formulas,
and the scalar `t=x^2` normalizer reduction is an even-integral formula; neither
defines the required posterior and head-renormalized candidate on one physical
reference measure.  Since `x ↦ x^2` has two branches, a direct scalar transport
must retain the sign branch and the induced weighted quotient measure.  Until
that joint-law construction proves the pushforward, a.e. absolute-discrepancy
formula, and tail integral, the physical R7 TV endpoint is blocked and remains
conditional; R7 stays `priority_unverified`.

### 2026-09-23 G2-2 fixed-rank local-slice localization reconciliation

`G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923.lean` closes the
narrow topological/measurable localization handoff that the preceding
fixed-anchor charge composition left open. A floor set
`U ∈ 𝓝[{z | normalRank z = normalRank x}] x` yields an ambient open `V`
through `x`; after explicitly taking
`A ∩ V ∩ {z | normalRank z = normalRank x}` for the literal
local/canonical zero-slice intersection `A`, the result is Borel, lies in
`U`, and remains inside the same canonical allocated stratum slice. It can
therefore be given a new local actual-slice/Hausdorff certificate.

The restriction is essential. NSR-S `HasCleanStratumCompatibility` does not
make a declared stratum constant-rank, so it gives no containment of raw `A`
in the rank locus. Moreover restriction to `V` can strictly lower Hausdorff
mass; the original area value and any positive lower bound cannot be carried
forward without an explicit area-preservation hypothesis. Thus the result
supplies neither the local positive-area certificate nor the Jacobian/product
measure, normal-tube, physical-mass, or tail bridges. G2-2 remains
`in_progress`.

### 2026-09-23 G2-2 cross-type RN calibration reconciliation

`G2_2CrossTypeRNCalibration20260923.lean` closes the actual differently typed
derivative by the explicit isometric product closing and ambient assembly,
then kernel-checks the normal-Gram metric determinant and its reciprocal for
the inverse.  Consequently a linear COV proof has a fixed orientation:
normal-Gram density belongs on the source for transport to raw product volume,
or reciprocal density belongs at the target when unweighted source volume is
pushed forward.  The volume-preserving `WithLp` conversion contributes no
factor.

This remains a derivative-volume calibration, not the selected G2-2 product
measure equality.  The bridge's normal and tangent measures are arbitrary
parameters, and NSR-S has not defined or identified their product with the
intrinsic product-volume measure.  Hence the new result cannot supply
`hpushforward`, the Gaussian coordinate-product identity, normal cylinder,
envelope, base charge, physical mass, or tail conclusion. G2-2 remains
`in_progress`.

### 2026-09-23 R7 square/sign branch-joint reconciliation

`R7SquareSignJointLawTransport20260923.lean` closes only the formal
branch-aware coordinate interface requested by the concrete-map audit.  It
keeps the literal map `(x,y) ↦ ((x^2, sign x),y)`, including the zero sign
branch, measurable and packages its pushforward from an arbitrary weighted
source measure.  Its L1 bridge is conditional on genuine measure equalities;
it does not turn a square-coordinate set identity, an even normalizer
integral, or a fixed-matrix COV identity into a posterior-law transport.

For the active R7 model, the earliest open gate is still the model-specific
joint-law calculation: an actual posterior and head-renormalized candidate on
one physical measure, the explicit two-sign `t^(-1/2)` branch density with
all RN/Jacobian factors, zero-fibre mass control before collapsing to the two
nonzero signs, and the resulting absolute-discrepancy/tail equality.  The
registered primitive proves none of those premises and establishes neither
probability status nor a physical TV limit.  R7 remains `priority_unverified`;
all 00--05 parent dispositions are unchanged.

## 2026-09-23 fixed-rank localized area update

`G2_2FixedRankLocalizedCanonicalSliceAreaCertificate20260923.lean` now gives
one exact replacement for the unsafe inference that an arbitrary ambient
localization preserves a pre-existing slice-area formula.  Given a literal
local/canonical zero-slice intersection, it selects a Borel fixed-rank
subpiece inside a certified ambient ball and proves that particular subpiece
has a measurable actual tangent realization and its intrinsic
Hausdorff/normal-Gram identity.  It cannot transfer a numerical area identity
to a separately supplied shrink, and it does not establish that the selected
piece has positive mass.  Thus it supplies a local G2-2 geometry certificate
only; G2-2 remains `in_progress`, with product measure/RN calibration,
cylindrical saturation, physical transport, and tail accounting still open.

### 2026-09-23 R7 branch-aware fixed-normal density reconciliation

`R7BranchAwareFixedNormalModel20260923.lean` registers the finite,
branch-retaining normal-coordinate atom omitted by the earlier square/sign
interface: each Boolean sign has its own fixed invertible matrix and affine
centre, and the physical normal-kernel integral pushes to the standard normal
coordinate integral with the proved `|det A_s|⁻¹` factor.  The two resulting
finite normal masses give exactly the reciprocal-determinant sign ratio.
Evidence and the exact scope boundary are recorded in
`R7_BRANCH_AWARE_JOINT_DENSITY_MODEL_AUDIT_20260923.md`.

This does not define the R7 likelihood-tilted posterior on `(X,Y)`, perform
the sign-half-line plus `X` integration, establish a parameter-dependent
Fubini/COV identity for `W=F(X,Y)/ε`, or identify the resulting probability
density with manuscript equation (58).  The physical candidate, its
normalizer, zero/sign-boundary treatment, and its L1 tail equality therefore
remain open.  No 00--05 gate changes; R7 remains `priority_unverified`.

### 2026-09-23 G2-2 normal–tangent product/Hausdorff calibration reconciliation

`G2_2NormalTangentProductHausdorffCalibration20260923.lean` now gives the
missing fixed-base linear interpretation of the raw product factors. For
intrinsic-normal×tangent rectangles, the forward rank-selected normal map
has the exact `normalGram` Hausdorff/product-volume coefficient. In the
literal `SourceNormal × SourceTangent` coordinate direction, its normal
inverse has exactly the reciprocal coefficient. The statements use actual
`Measure.prod`/product-space `volume`, not an implicit norm or type
identification.

The result is not a measure disintegration for a nonlinear COV image.
Canonical allocated cells are only known Borel and can be curved or otherwise
nonproduct; the formal development still lacks a variable-Jacobian/RN
restricted pushforward and a proof that its normal conditional equals the
Hausdorff-calibrated factor. It consequently cannot discharge the refined
product-mass `hpushforward`, cylinder, envelope, physical-mass, or tail
premises. G2-2 remains `in_progress`; no 00→05 gate changes.


### 2026-09-23 R7 branch-joint common-measure posterior algebra reconciliation

`R7BranchJointPosteriorCommonMeasure20260923.lean` makes one formerly implicit algebraic layer explicit: the physical state is `Bool × X`, retaining both inverse-square branches, and a raw posterior and raw candidate are densities against one supplied common measure.  With one positive normalizer, its kernel-checked identity is exactly `TV = (2 Z)⁻¹ ∫ ‖rawPosterior - rawCandidate‖`; a raw L1 tail identity then gives `TV = tail / Z`.  It is compatible with the existing square/sign joint-law interface because it keeps the branch index instead of collapsing the two branches.

The shared measure, its relation to the R7 `(x,y)` physical law, both density normalizations, the `x ↦ x²` weighted branch pushforward (including `t^(-1/2)`, all normal RN/Jacobian factors, and zero-branch mass), and the raw absolute-discrepancy/tail identity are all still premises outside this module.  Thus it does not establish a physical posterior law or TV convergence, and R7 remains `priority_unverified`; no 00→05 parent gate changes.

### 2026-09-23 reconciliation — nonlinear weighted product-disintegration remains conditional

`G2_2NonlinearProductDisintegrationInterface20260923.lean` records the valid
restriction step after the linear rectangle and cross-type RN calibrations:
a global identity `Measure.map T (μ.withDensity J) = κ`, together with
`sourceCell = T ⁻¹' productCell`, yields the selected-cell weighted transport
and integral formula. It is registered with focused evidence in
`G2_2_NONLINEAR_PRODUCT_DISINTEGRATION_EVIDENCE_20260923.md`.

This does not reconcile the active G2-2 gate. NSR-S does not define/prove a
chosen nonlinear `T` whose weighted global pushforward is the required normal
× tangent product measure, nor does it establish the allocation subcell as
its literal preimage. The existing coordinate-transition facts are set-level.
Hence no G2-2 COV, normal-tube, charge, tail, or paper-level result is
promoted; status remains `in_progress`.

### 2026-09-23 G2-2 fixed-rank localized positive-area criterion reconciliation

`G2_2FixedRankLocalizedPositiveArea20260923.lean` now isolates the valid
local route to positive slice mass.  A tangent-domain cell containing a ball
of positive radius has positive intrinsic tangent Hausdorff measure; with a
measurable strictly positive normal-Gram floor, the exact actual-slice
normal-Gram area formula makes its image have positive intrinsic Hausdorff
measure.  This is an explicit conditional bridge, registered with
`G2_2_FIXED_RANK_LOCALIZED_POSITIVE_AREA_AUDIT_20260923.md`.

The existing fixed-rank localization only constructs a Borel restricted image
and an area identity.  It proves neither that the localized local/canonical
intersection contains a tangent ball nor a uniform measurable floor for the
actual normal-Gram density.  In particular, membership of the anchor gives
only nonemptiness, which cannot establish positive Hausdorff mass in positive
dimension.  Therefore the result does not alter the G2-2 `in_progress`
disposition or supply product disintegration, physical Gaussian mass,
slice-charge positivity for NSR-S, or a tail conclusion.

### 2026-09-23 G2-2 exact coordinate-preimage reconciliation

`G2_2CoordinateCellExactPreimage20260923.lean` closes one precisely scoped
set-level gap in the registered nonlinear product-disintegration interface.
For the actual frozen Euclidean coordinate transition
`T = WithLp.ofLp ∘ e`, the project now proves
`e ⁻¹' (chart '' cell) = T ⁻¹' canonicalOwnedCoordinateSubcell … cell`.
The result is stronger than a mere image equality because `T` is separately
proved injective; it therefore legitimately instantiates the interface's
literal source-preimage premise for the Euclidean coordinate cell of any
refined allocation subcell.

No measure statement follows.  In particular the existing NSR-S development
still lacks the global weighted pushforward/Radon--Nikodym calibration for
this `T`, including its normal-Gram determinant and a specified
normal×tangent product measure.  It also has not transformed the allocated
Borel cell into a product rectangle.  Consequently the nonlinear product
transport, Gaussian physical mass, normal-tube charge, tail, and all parent
00--05 conclusions remain open; G2-2 remains `in_progress`.

## 2026-09-23 — R7 finite branch common-measure reconciliation

`R7FiniteTwoBranchCommonMeasureBridge20260923.lean` supplies a fixed-model
normalization certificate only. Its Bool-counting × Euclidean-Lebesgue
reference measure and exact raw branch kernels give the stated joint-mass and
unit-mass conclusions only under the explicit joint-integrability premise.
The task neither constructs the physical R7 posterior measure nor supplies
square/sign weighted pushforward, candidate discrepancy, or tail evidence.
Accordingly no 00→05 parent gate changes: R7 remains `priority_unverified`.


### 2026-09-23 G2-2 actual-slice ambient-ball tangent occupancy reconciliation

`G2_2ActualSliceTangentBallOccupancy20260923.lean` supplies the previously
missing local-chart fact at an owned anchor: every positive ambient ball around
that anchor has a positive tangent-ball preimage under the actual frozen-normal
slice, and this small image remains in the literal zero fibre.  This is a
kernel-checked local consequence of strict Euclidean inverse continuity, base
recovery, and the owned fixed-level slice window.

It does not establish tangent-ball occupancy for an allocated canonical child.
The canonical allocation is a Borel disjointification, and its intersection
with the local slice can have empty own trace; the formal least-index
countermodel remains applicable.  Hence the local/canonical fixed-rank slice
in the positive-area criterion still lacks the required relative-open or
positive-tangent-measure certificate.  No G2-2 product transport, physical
mass, tail, or 00→05 parent-gate conclusion is promoted; G2-2 remains
`in_progress`.


### 2026-09-23 G2-2 ambient-ball actual-slice positive-area reconciliation

`G2_2AmbientBallActualSlicePositiveArea20260923.lean` now composes the
owned-anchor ambient-ball tangent occupancy result with the local
normal-Gram positive-area criterion.  Conditional on a measurable strictly
positive density floor and the exact area identity for that particular tangent
ball, it yields a positive intrinsic Hausdorff-measure actual-slice subimage
inside the literal ambient zero fibre.  The radius itself is supplied by the
strict local inverse/owned-stratum occupancy theorem.

This does not solve the active fixed-rank canonical-slice obligation.  The
project still does not prove that a canonical allocated child, or its
fixed-rank local intersection, contains this tangent ball; nor does it derive
the required density floor and exact ball area formula there.  Consequently
there is no canonical slice-charge, nonlinear COV/product transport, physical
Gaussian mass, tail, or 00→05 parent-gate promotion.  G2-2 remains
`in_progress`.

### 2026-09-23 G2-2 aligned canonical-child tangent-ball charge reconciliation

`G2_2AlignedCanonicalChildTangentBallCharge20260923.lean` now records the strongest local charge conclusion supported by the current atoms: after an explicit tangent cell is aligned exactly with one literal local/canonical zero-fibre child, contains a positive tangent ball, lies in the returned relative density-floor neighbourhood, has a measurable positive normal-Gram floor, and carries the exact normal-Gram area identity, the child receives both a quantitative `c * H^n(image) ≤ sliceCharge k` lower bound and a strictly positive charge.

Those are assumptions, not consequences of NSR-S. Local inverse continuity yields only ambient-ball tangent occupancy; Borel canonical disjointification may cut every such neighbourhood. Thus no global allocated-child occupancy, nonlinear product transport, physical Gaussian bound, normal-tube comparison, tail estimate, or parent gate closure follows. G2-2 remains `in_progress`.

### 2026-09-23 R7 scalar square-Gaussian coordinate reconciliation

`R7ScalarSquareGaussianCoordinate20260923.lean` now supplies a checked
one-dimensional positive-branch COV with the exact `(2 sqrt t)^{-1}`
Jacobian and the corresponding half-Gaussian mass. The negative branch is
separately shown to have the same scalar Gaussian integral. This identifies
one required factor in a future square/sign law; it does not identify a
measure pushforward for the tagged map `(x,y) ↦ ((x², sign x),y)`.

No physical reference measure, zero-branch-null certificate, normal
Radon--Nikodym factor, actual R7 posterior/candidate densities, or physical
L1-to-tail equality has been supplied. Hence no 00→05 parent gate changes and
R7 remains `priority_unverified`.

### 2026-09-23 R7 full sign-labelled scalar square COV reconciliation

`R7FullSignSquarePushforward20260923.lean` extends the earlier positive
square-coordinate atom to both nonzero scalar inverse branches.  It
kernel-checks the branch-tagged **Bochner-integral** identity for
`x ↦ (x², sign x)`: the positive and negative branches each use the literal
`(2 sqrt t)⁻¹` density on `t > 0`, and their Gaussian masses sum to
`sqrt (pi / b)` when `b > 0`.  The two branch labels remain distinct.

This does not produce the needed measure identity
`Measure.map squareSignJointCoordinate (...) = ν`.  In particular, there is
still no arbitrary-Borel `ENNReal` COV, product/reference measure
construction, zero-branch-null certificate, normal-coordinate RN factor,
or identification with R7's physical posterior and candidate laws.
Consequently no 00→05 parent gate changes: R7 remains
`priority_unverified`.

### 2026-09-23 G2-2 interior canonical-child tangent-ball charge reconciliation

`G2_2InteriorCanonicalChildTangentBallCharge20260923.lean` records a sharper
conditional route than exact preselected-cell alignment.  When a *specified*
literal canonical allocated child is an ambient neighbourhood of the owned
zero-fibre anchor, local inverse continuity supplies an actual tangent ball
whose image belongs to that exact child and to the zero fibre.  With explicit
positive `G_q` and normal-Gram floors, normal-Gram measurability, an exact
area formula, and matching slice dimension, the module derives a quantitative
same-child slice-charge lower bound and strict positivity.

The interior condition is not derived from NSR-S.  The module also
kernel-checks that the singleton at zero contains no positive ball, so
Borelness, membership, countability, and disjoint ownership cannot imply it.
The existing derived `G_q` floor is only rank-relative, and the required
normal-Gram/area inputs are still not supplied for a canonical child.
Consequently this establishes neither an unconditional canonical charge nor
G2-2 COV/product transport, physical mass, normal-tube, tail, or parent-gate
conclusion.  G2-2 remains `in_progress`.

### 2026-09-23 G2-2 refined global weighted COV composition reconciliation

`G2_2RefinedGlobalWeightedCOVComposition20260923.lean` turns the actual
coordinate-cell preimage into a correct measure-level composition conditional
on a global weighted COV/Radon--Nikodym certificate. For the literal map
`T = WithLp.ofLp ∘ e`, `map T (volume.withDensity J) =
normalMeasure.prod tangentMeasure` restricts to the canonical Borel subcell;
an explicit on-cell factorization then matches `J * productWeight ∘ T` with
the existing inverse-COV determinant-weighted Gaussian integrand.

Neither that global equality, `J`, the normal×tangent product measure, nor the
density factorization follows from NSR-S. This is not nonlinear disintegration
or unconditional physical Gaussian transport for allocated cells, so it gives
no same-cell charge, tail, or 00--05 parent-gate conclusion. G2-2 remains
`in_progress`.

### 2026-09-23 R7 finite indicator-COV measure-map reconciliation

`R7MeasureMapFromIntegrals20260923.lean` now provides the exact finite-measure
upgrade from a family of Bochner indicator identities to a `Measure.map`
equality. It retains all three required inputs: measurable transport, finite
total source and target masses, and equality for every measurable target
indicator. The proof explicitly prevents `ENNReal.toReal` from turning an
infinite-mass discrepancy into the vacuous real equality `0 = 0`.

The existing `R7FullSignSquarePushforward20260923.lean` result remains a
whole-half-line, two-branch real integral COV. It supplies neither the
finite-window measures nor an arbitrary-Borel `ENNReal`/indicator COV needed
by this bridge. It also supplies no zero-fibre null result, auxiliary product
law, normal RN factor, or physical-posterior identification. Therefore R7
remains `priority_unverified` and no 00→05 gate is advanced.

### 2026-09-23 G2-2 frozen linear weighted-COV reconciliation

`G2_2FiniteLinearSubclassWeightedProductCOV20260923.lean` resolves the former cross-type calibration gap for the **frozen finite-dimensional derivative map** itself: Haar uniqueness supplies a positive scalar and its reciprocal makes `WithLp.ofLp ∘ euclideanRankSelectedProductDerivativeEquiv` push ambient Lebesgue volume exactly to literal normal×tangent product volume, globally and on every Borel coordinate cell. This is a derived NSR-S specialization, not an added measure axiom.

The refined physical route still needs a proof that its nonlinear local inverse Jacobian and physical Gaussian integrand factor through this frozen constant on the selected cell. No such equality follows merely from the linear calibration. Product-cell geometry, normal cylinder, same-cell charge, and tail obligations remain open. G2-2 therefore remains `in_progress`.

### 2026-09-23 G2-2 raw-source interior / disjointification reconciliation

`G2_2RawCanonicalSourceInterior20260923.lean` proves a real local fact that
is available from the current NSR-S geometry: every literal zero-fibre anchor
has an ambient ball inside its selected **raw** canonical source.  It can be
combined with existing inverse-chart continuity to localize an actual tangent
ball before allocation.

`G2_2DisjointificationInteriorObstruction20260923.lean` also proves why this
does not solve the active gate.  In the literal two-open-interval
least-index cover, the boundary point belongs to its allocated child but no
ambient ball about it does.  Thus no inference from raw openness to final
Borel-child interior is valid.  The raw result supplies neither a canonical
slice inclusion, an intrinsic charge lower bound, product/RN transport,
physical Gaussian mass, normal-tube estimate, tail bound, nor a 00→05 gate
closure.  G2-2 remains `in_progress`.

### 2026-09-23 G2-2 raw-source overlap accounting reconciliation

`G2_2RawSourceOverlapReassembly20260923.lean` proves the valid cover
inequality
\[
\mu(B)\leq\sum_n\mu(B\cap U_n)
\]
for raw source sets `U_n`, and a finite-head counterpart.  Thus an explicitly
finite local argument may retain an overlap-counted charge on its right-hand
side.  The result does not reconstruct the disjoint canonical slice-charge
budget in the opposite direction.

The route that substitutes raw overlapping charges for the global canonical
budget is retired: already with `U_n = X` on a one-point probability space,
the raw series is infinite although least-index allocation has total charge
one.  Current NSR-S source selection imposes neither local finiteness nor a
uniform overlap bound.  A weighted partition/reassembly theorem, bounded
multiplicity certificate, or direct same-cell allocation theorem remains
necessary.  G2-2 stays `in_progress`; no 00→05 gate advances.

### 2026-09-23 R7 finite-window sign-square map assembly reconciliation

`todo/R7_FINITE_WINDOW_SIGN_SQUARE_MAP_AUDIT_20260923.md` isolates a plausible finite-window instantiation of the existing indicator-to-map bridge. It is not yet Lean-assembled: the proof must convert the source restriction to the `Ioi 0` pulled-back indicator integral, convert the restricted `ENNReal.ofReal` Jacobian density through `integral_withDensity_eq_integral_toReal_smul`, and establish finite masses on explicit intervals bounded away from zero. The whole-half-line sign-square theorem remains only a real integral COV; no arbitrary-Borel map law, joint branch law, or physical posterior identification follows. R7 remains `priority_unverified`.


### 2026-09-23 G2-2 frozen-Haar / live inverse-COV density reconciliation

`G2_2FrozenHaarGaussianDensityMatch20260923.lean` closes the algebraic
interface between the derived frozen finite-dimensional weighted COV and the
existing refined physical inverse-COV mass identity. For the actual frozen
derivative `e`, its positive Haar factor `H` induces the literal
normal×tangent density `p ↦ H * rho (e⁻¹ (WithLp.toLp p))`; kernel checking
proves that multiplication by the frozen COV source density `H⁻¹` recovers
the full live coordinate density `rho`. The composed theorem consequently
uses derived product-volume transport, rather than postulating an unrelated
`J`, global pushforward, or on-cell equality.

This does **not** say `H⁻¹` is the nonlinear inverse-COV Jacobian. `rho`
contains that live Jacobian together with prior and likelihood, and its
pullback may couple normal and tangent variables. The theorem retains
measurability of the pulled density and all existing refined C¹-window, Borel
cell, and integrability premises. It supplies no normal/tangent factorization,
product geometry, normal cylinder, envelope, slice charge, tail, or 00--05
parent conclusion. G2-2 remains `in_progress`.

### 2026-09-23 G2-2 frozen-Haar coupled normal-tube reconciliation

`G2_2FrozenHaarCoupledNormalTube20260923.lean` connects the previously derived
frozen-Haar physical-to-product integral with the existing normal-tube
same-cell bridge in its strongest currently justified form. If the coupled
pullback density is bounded on a certified cylinder by an explicitly given
normal envelope times an explicitly given tangent/base weight, and the two
corresponding integrals are controlled, then the physical cell is bounded by
that normal constant times its literal canonical `sliceCharge`.

The bridge does not turn Haar calibration into normal/tangent independence.
It preserves the exact COV identity, cylinder, envelope, measurability,
normal-integral, and base-charge requirements as separate hypotheses. None
is currently derived for generic NSR-S allocated cells. Thus it supplies no
uniform physical tail, G2-2 completion, or 00→05 promotion; G2-2 remains
`in_progress`.

### 2026-09-23 G2-2 globally linear subclass reconciliation

The affine-sheet candidate gives genuine linear residual geometry and the
frozen derivative has a derived weighted product COV, but it is not currently
a true Euclidean `NSRSFibreSkeleton` realization.  Closing even a scoped
same-cell result needs five further facts: (1) Euclidean skeleton plus clean,
ownership, and nonescape certificates; (2) global affine identification of
the rank-selected local inverse; (3) a positive-thickness rectangular or
cylindrical allocated cell; (4) the exact Gaussian product envelope and
constants; and (5) countable exhaustion, finite-head/evidence, relative-tail,
and observable data for BL.  The present least-index canonical allocation is
already known not to preserve the interior required by (3).  Therefore no
linear G2-2/G2-3 closure is claimed and no status changes.

### 2026-09-23 R7 finite positive-branch map reconciliation

`R7FinitePositiveBranchMap20260923.lean` now converts the positive-half-line
scalar COV into an actual `Measure.map` equality on every Borel window `J`
**conditional on finite source and target total masses**.  Its source is the
literal `volume.restrict (Ioi 0 ∩ squareMap ⁻¹' J)` and its target is the
literal Jacobian-weighted restriction.  The result has no unproved
measure-level conversion step.

The finite assumptions are not derived for `Icc a b` or any other concrete
window.  Therefore the checked statement is a finite-measure interface, not
a bounded-away-from-zero interval theorem.  It does not establish the second
branch, a sign-labelled joint law, a zero-fibre null statement, an R7 physical
posterior identification, or total-variation convergence.  R7 remains
`priority_unverified`; no 00→05 gate changes.

### 2026-09-23 affine coupled normal-envelope model reconciliation

`G2_2AffineCoupledNormalEnvelope20260923.lean` proves an explicit
finite-dimensional analytic witness for the missing *type* of estimate in the
frozen-Haar normal-tube bridge: the genuinely coupled density
`exp (-((a+t)^2+t^2))` is bounded by `exp (-(a^2/2)) * 1`, and its normal
factor has a finite `2R` bound on `[-R,R]`. The cross term is retained, so the
result is an envelope rather than a claimed normal/tangent factorization.

The witness is not attached to any live NSR-S inverse-COV density, canonical
allocated cell, `NSRSFibreSkeleton`, or physical posterior. It therefore does
not discharge the cylinder, COV, base-charge, or tail premises of
`G2_2FrozenHaarCoupledNormalTube20260923`; it causes no 00→05 promotion and
G2-2 remains `in_progress`.


### 2026-09-23 G2-2 front-loaded local-ball allocation reconciliation

`G2_2FrontloadedLocalBallAllocation20260923.lean` provides a valid way to
retain ambient interior at one chosen zero-fibre anchor: front-load that
anchor's open canonical source, intersected with the open residual near-level
domain, then disjointify the remaining canonical-source cover.  The first
allocated cell is a neighbourhood of the anchor; all cells are Borel and
pairwise disjoint, cover the same near-level domain, and lie in the canonical
physical region.  A positive supplied local sub-slice measure remains positive
in that first cell.

The allocation depends on `x` and is not the fixed
`nearLevelCanonicalAllocatedCell` family used in `sliceCharge`, finite heads,
and residual tails.  The measure lemma is not a canonical charge theorem.
Until a reassembly/comparison theorem preserves the global budget (for example
by bounded multiplicity, trace, partition of unity, or a replacement tail
identity), it cannot enter the G2-2 tail chain.  G2-2 remains `in_progress`;
there is no 00→05 promotion.

### 2026-09-23 R7 finite `Icc` positive-branch reconciliation

`R7IccFinitePositiveBranch20260923.lean` closes the previously explicit
finite-mass premises for the literal positive square-coordinate map on each
`Icc a b` with `0 < a ≤ b`.  It proves finite source support through
`Icc 0 (sqrt b)` and finite Jacobian-weighted target mass through the local
bound `(2 sqrt t)⁻¹ ≤ (2 sqrt a)⁻¹`, then invokes the already checked
arbitrary-Borel finite map bridge.

This remains a finite positive coordinate-window theorem. It neither crosses
the singular zero fibre nor supplies the reflected branch, a tagged joint
law, a physical posterior identification, a normalizer/tail estimate, or a
TV conclusion. It therefore causes no 00→05 promotion; R7 remains
`priority_unverified`.

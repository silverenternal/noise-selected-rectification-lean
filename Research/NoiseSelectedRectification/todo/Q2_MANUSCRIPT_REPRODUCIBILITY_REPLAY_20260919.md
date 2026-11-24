# Q2 manuscript reproducibility replay (2026-09-19)

This is a current-source replay artifact for the one-week delivery gate. It
records commands actually run from the repository root and their observable
outputs. It is reproducibility evidence only: it does not promote R7 or R4 to
a priority, novelty, or submission-ready claim.

## Commands and results

Repository root:

```text
/home/hugo/codes/noise-selected-rectification-lean
```

```sh
lake build FlowAArchitectureProofs
```

Result: exit `0`, `Build completed successfully (9559 jobs)`.

```sh
lake env lean scripts/NSRTrustedBoundary.lean
```

Result: exit `0`, `NSR transitive trusted boundary checked 12792 VPSP declarations`.
This is a trusted-boundary replay, not a claim that analytic manuscript gaps
are closed.

```sh
python3 scripts/NSRAuditCoverage.py \
  --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260919_q2.json
```

Result: exit `0`, `425 cited Lean sources, 909 local sources in import closure,
0 missing, 0 uncovered`. The machine-readable snapshot is kept beside this
record. Coverage checks citation/import closure, not theorem novelty.

```sh
cd Research/NoiseSelectedRectification/manuscript/en
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

Result: exit `0`, `Output written on main.pdf (16 pages, 422418 bytes)`.

## Hashes

SHA-256 values identify the replayed source and generated PDF:

```text
ec7c4a93d5bfa7ec43c9accd17405ffe5b3637191a55214e8ea7cb4e43502756  manuscript/en/main.pdf
ebac7c55394b69fa166eaa6b590636c9717bdb7dd8c28ce228249c577a42f331  manuscript/en/main.tex
cf6abb625668378b1a866a09de3211c6bd017f214321c7f71686e1dfb591ab6f  manuscript/REPRODUCIBILITY.md
8cd1511c993198fc1326c49ca044bc390778d843c3f7bbbeaa1c2728498dbd16  todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260919_q2.json
```

The worktree is dirty, so this replay is against current files rather than the
historical `2825f900...` commit. Any submission archive must be made from a
clean commit and regenerate these hashes. The replay does not establish the
unresolved global G1-2/G2-1/G2-3 bridges, G3/G4 limits, or R7/R4 priority.

## Gate disposition

This closes the reproducibility-artifact subtask for the Q2 delivery standard.
R7 and R4 remain `priority_unverified` until complete scope-matched proof,
theorem-page primary comparison, independent audit, and dated journal evidence
are present.

## Post-registration replay addendum (same day)

After registering the R7 sign-ratio and R4 Voronoi atoms, the repository-root
checks were rerun against the current worktree:

```text
lake build FlowAArchitectureProofs                         exit 0, 9559 jobs
lake env lean scripts/NSRTrustedBoundary.lean             exit 0, 12792 declarations
NSRAuditCoverage.py --output ..._final.json                exit 0, 425 cited / 909 closure
                                                           0 missing / 0 uncovered
git diff --check                                           passed
```

The earlier hashes above remain valid for the earlier manuscript replay; the
post-registration Lean replay changes only the registered proof/evidence
closure. Neither replay promotes R7/R4 priority or any blocked parent gate.

### Final proof-registration refresh

The final registration set was replayed with `lake build FlowAArchitectureProofs`
(9562 jobs), `lake env lean scripts/NSRTrustedBoundary.lean` (12799
VPSP declarations), and coverage (428 cited / 912 closure, zero missing or
uncovered). The R4/R7 additions remain scope-limited proof atoms; they do not
establish priority or submission readiness.

### Final extension replay

The current registered tree was replayed again: `lake build
FlowAArchitectureProofs` completed 9564 jobs; the trusted boundary checked
12810 declarations; coverage was 430 cited / 914 local with zero missing or
uncovered. These are reproducibility checks and do not establish R4/R7 priority
or submission readiness.

### Latest registration replay

The current tree now replays at 9566 FlowA jobs, 12818 trusted-boundary
declarations, and 432 cited / 916 local coverage with zero missing or
uncovered sources. This is registration evidence only; R4/R7 priority and
submission readiness remain unverified.

### Latest scalar/mass registration replay

The current tree replays at 9568 FlowA jobs, 12828 trusted-boundary
declarations, and 434 cited / 918 local coverage with zero missing or
uncovered sources. This remains reproducibility evidence and does not establish
R4/R7 priority or submission readiness.

### Repaired-atom final replay

The current tree now replays at 9570 FlowA jobs, 12840 trusted-boundary
declarations, and 436 cited / 920 local coverage with zero missing or
uncovered sources. The repaired atoms remain scope-limited evidence and do not
establish R4/R7 priority or submission readiness.

### Jacobian-scaling final replay

The current tree replays at 9572 FlowA jobs, 12843 trusted-boundary
declarations, and 438 cited / 922 local coverage with zero missing or
uncovered sources. This remains reproducibility evidence only.

### Compensated-integral/partition replay

The current tree replays at 9574 FlowA jobs, 12847 trusted-boundary
declarations, and 440 cited / 924 local coverage with zero missing or
uncovered sources. This is reproducibility evidence only.

### 2026-09-21 trusted-boundary normalization replay

After deduplicating trusted imports and repairing one malformed import token,
the current tree replays at 9576 FlowA jobs, 12857 trusted declarations, and
440 cited / 926 local coverage with zero missing or uncovered sources.

### 2026-09-21 precision-transport replay

The current registered tree replays at 9578 FlowA jobs, 12868 trusted
boundary declarations, and 444 cited / 928 local coverage with no missing or
uncovered sources. This remains reproducibility evidence only.

### 2026-09-21 — R7 normalized compensated-density rescaling replay

After registering `R7FixedMatrixNormalizedDensityRescaling20260921.lean`, the
focused module replay passed with only Lean's standard logical dependencies
(`propext`, `Classical.choice`, `Quot.sound`). The full target replay passed
at 9581 jobs, and the trusted boundary checked 12880 VPSP declarations. This
is reproducibility evidence for one scoped fixed-matrix identity only; it does
not certify node 5's full joint-density formula, a phase trichotomy, or a
submission claim.

### 2026-09-21 — R7 normal-coordinate expectation registration

`R7FixedMatrixNormalCoordinateExpectation20260921.lean` was registered as a
focused fixed-matrix conditional-density atom.  Its focused Lean replay and
axiom print contain only `propext`, `Classical.choice`, and `Quot.sound`.  It
is deliberately not evidence for Node 5's full joint density: the current
source has no product tilted-law/pushforward API for `(X,W)`.  This entry does
not change R7 priority or submission readiness.

### 2026-09-21 — R4 global relative-moment manuscript integration replay

The scoped R4 current source was compiled twice with `pdflatex -halt-on-error`
to `/tmp/nsr_r4_moment_integration_20260921_v2`. The second pass had no
warnings or layout diagnostics and produced an eight-page A4 PDF. Exact hashes
and the independent text/claim audit are recorded in
`R4_GLOBAL_RELATIVE_MOMENT_MANUSCRIPT_INTEGRATION_AUDIT_20260921.md`. This is
reproducibility evidence for a conventional scalar theorem only; it does not
establish R4 priority or submission readiness.

## 2026-09-21 — registered G1-2 local-section interface replay

After registration of `G1_2AllocatedLocalSectionImageRealization20260921.lean`,
focused Lean compilation and the project-wide replay passed. The trusted
boundary checked 12,901 VPSP declarations; coverage found 450 cited Lean
sources and 934 local import-closure sources, with 0 missing and 0 uncovered.
This replay verifies registration and proof-term closure only. The new theorem
retains all allocated-to-section and window geometry as hypotheses, so it does
not change the G1-2/G2-1 dispositions.

## 2026-09-21 — G1-2 forward actual-slice certificate replay

After registering `G1_2AllocatedForwardSliceForcesFibrePurity20260921.lean`,
focused Lean replay passed with only `propext`, `Classical.choice`, and
`Quot.sound`.  The full target replay passed at 9586 jobs; the trusted boundary
checked 12,904 VPSP declarations; audit coverage found 452 cited Lean sources
and 936 local sources in the import closure, with 0 missing and 0 uncovered.
This verifies the registered conditional proof term.  The theorem requires an
explicit forward allocated-piece-to-local-actual-slice inclusion and does not
claim allocation or owner incidence automatically supplies fibre purity.

### 2026-09-21 — G2-1 countable two-sided local-section composition replay

After registering `G2_1CountableLocalSectionCertificateComposition20260921.lean`,
its focused Lean replay and printed axiom closure passed with only `propext`,
`Classical.choice`, and `Quot.sound`. `lake build FlowAArchitectureProofs`
passed at 9587 jobs; the transitive trusted boundary checked 12,905 VPSP
declarations; coverage found 453 cited Lean sources and 937 local import-closure
sources, with 0 missing and 0 uncovered. This verifies the conditional
composition and registration only. The two per-piece actual-zero-slice image
inclusions remain assumptions, and the stronger single-piece pullback theorem
does not instantiate arbitrary caller cells; no general G1-2/G2-1 closure or
submission claim follows.

### 2026-09-21 — G1-2 supplied refined-neighbourhood allocation replay

After registering `G1_2RefinedSourceWindowCountableAllocation20260921.lean`,
its focused Lean replay passed with only `propext`, `Classical.choice`, and
`Quot.sound`.  `lake build FlowAArchitectureProofs` passed at 9589 jobs; the
transitive trusted boundary checked 12,912 VPSP declarations; audit coverage
found 455 cited Lean sources and 939 local sources in the import closure, with
0 missing and 0 uncovered.  This validates the conditional countability and
disjointification proof term only.  The atom still requires an explicit
ambient-open, centre-containing `commonWindow` family and does not establish a
local NSR-S source-window, slice-image, area, or submission result.

### 2026-09-21 — G1-2 owned common-window ambient-germ replay

After registration of `G1_2CommonWindowAmbientNeighborhood20260921.lean`,
focused replay and its axiom print passed with only `propext`,
`Classical.choice`, and `Quot.sound`.  The full target replay passed at 9,590
jobs; the transitive trusted boundary checked 12,913 VPSP declarations;
coverage found 456 cited Lean sources and 940 local import-closure sources,
with 0 missing and 0 uncovered.  The boundary script found no `sorry`, custom
axiom, or opaque source, and `git diff --check` passed.  This replay proves
only the fixed owned-centre ambient-ball intersection with the literal zero
fibre is represented on its fixed common coordinate window.  It does not
rebuild the existing allocation as such a cover, so G1-2/G2-1 remain
`in_progress`.

### 2026-09-21 — G1-2 ambient refined-allocation actual-slice replay

After registering `G1_2AmbientRefinedAllocationActualSlice20260921.lean`, its
focused Lean replay and both axiom prints passed with only `propext`,
`Classical.choice`, and `Quot.sound`.  `lake build FlowAArchitectureProofs`
passed at 9,591 jobs.  The transitive trusted boundary checked 12,915 VPSP
declarations; coverage found 457 cited Lean sources and 941 local sources in
the import closure, with 0 missing and 0 uncovered.  The source-boundary
script found no `sorry`, custom axiom, or opaque source and `git diff --check`
passed.  This replay validates a countable ambient allocation whose
zero-fibre restrictions have forward actual-slice-image containment.  It does
not validate image equality, tangent pullbacks, areas, the pre-existing
near-level allocation, or a G1-2/G2-1 closure.

### 2026-09-21 — G1-2 ambient zero-fibre ball local-section replay

`G1_2AmbientBallLocalActualSection20260921.lean` was registered with focused
evidence at `G1_2_AMBIENT_BALL_LOCAL_ACTUAL_SECTION_EVIDENCE_20260921.md`.
Its theorem is intentionally scoped to one owned ambient ball intersected with
the literal zero fibre.  It validates Borelness, a measurable actual-slice
normal cell, two directed graph relations, coordinate closed-ball containment,
and the inherited normal-Gram Hausdorff identity.  It does not turn refined
or allocation cells into two-sided slice images and does not close G1-2/G2-1.
Full replay counts are appended after the registered build.

### 2026-09-21 — G1-2 ambient zero-fibre ball local-section full replay

Focused compilation and the transitive trusted-boundary audit passed after
registration of `G1_2AmbientBallLocalActualSection20260921.lean`.  The
boundary checked 12,916 VPSP declarations.  Coverage found 458 cited Lean
sources and 942 local import-closure sources, with 0 missing and 0 uncovered;
the boundary script and `git diff --check` passed.  This validates exactly the
single-centre `ball ∩ zeroFibre` certificate recorded in its evidence, not a
two-sided image certificate for refined or allocated cells.

### 2026-09-21 — G1-2 ambient-ball Borel-restriction full replay

`G1_2AmbientBallRestrictedLocalActualSection20260921.lean` was registered with
focused evidence at
`G1_2_AMBIENT_BALL_RESTRICTED_LOCAL_ACTUAL_SECTION_EVIDENCE_20260921.md`.
It proves the Borel-restriction form of the local certificate: every Borel
subset of one owned ambient ball's literal zero-fibre part has a measurable
normal cell, exact two-sided actual-slice image realization, and the inherited
normal-Gram Hausdorff identity.  `lake build FlowAArchitectureProofs` passed at
9,593 jobs; the trusted boundary checked 12,917 VPSP declarations; coverage
found 459 cited Lean sources and 943 local import-closure sources, with 0
missing and 0 uncovered.  The boundary script and `git diff --check` passed.
This replay does not assemble the refined cells globally: their ambient
allocation is distinct from the `nearLevelAllocatedRectanglePiece` family
required by the present G2-1 composition theorem.  G1-2/G2-1 remain
`in_progress`.

### 2026-09-21 refined global-area replay

Registered and replayed the refined actual-slice zero-fibre area assembly:
`lake build FlowAArchitectureProofs` passed (9,595 jobs); the transitive
trusted boundary checked 12,924 declarations; coverage reported 461 cited and
945 closure sources with zero missing and zero uncovered; the boundary script
passed.

### 2026-09-21 G2→G4 hard-proof replay

After registering refined rank-piece area, normal-tube/COV transport,
moving-normalizer BL, weak-source, and closed-graph kernels, the full target
replay passed with 9,615 jobs; the trusted boundary checked 12,983
declarations and the boundary script passed without `sorry`, custom axioms or
opaque source declarations.

### 2026-09-23 focused G2-2 atom registration

`G2_2CanonicalEuclideanCoordinateIdentification20260921.lean` and
`P2NSRSCanonicalSliceChargeAreaLowerBound20260921.lean` were independently
focused-compiled before registration.  Their printed axiom reports have only
`propext`, `Classical.choice`, and `Quot.sound`.  A global replay is required
before recording new aggregate job, boundary, or coverage counts.
### 2026-09-23 G2-2 coordinate/charge full replay

The required replay now passed: `lake build FlowAArchitectureProofs` completed
9,627 jobs; `scripts/NSRTrustedBoundary.lean` checked 13,007 VPSP declarations;
and `scripts/check_nsr_trusted_boundary.sh` passed.  The coverage snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_g2coordinate.json` records 493 cited
sources, 977 closure sources, and 0 missing or uncovered.  `git diff --check`
and the source `sorry` scan passed.  This is reproducibility evidence for the
registered conditional bridge atoms, not evidence that their restricted
pushforward, density, cylinder, envelope, base-charge, or NSR-S tail
premises have been instantiated.

### 2026-09-23 R7 critical log-tail endpoint registration (focused only)

`R7CriticalLogTailEndpointComposition20260923.lean` was semantically reviewed
and added to the `FlowAArchitectureProofs` root list and trusted-boundary
imports.  Focused `lake env lean` compilation of the module passed and its
three axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`; a focused source scan found no `sorry` or `sorryAx`.  This entry
does **not** report a full Lake build, trusted-boundary replay, source-boundary
script, or coverage snapshot.  Its TV conclusion remains conditional on an
unproved physical-TV-to-scalar-tail domination bridge, so it does not support
Q2 readiness or alter R7's `priority_unverified` status.

### 2026-09-23 R7 endpoint and G2-2 intersection full replay

Following both registrations, `lake build FlowAArchitectureProofs` passed at
9,629 jobs.  The trusted boundary checked 13,019 VPSP declarations; the
source-boundary script, `sorry` scan, and `git diff --check` passed.  Coverage
snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_endpoint.json` reports 495
cited and 979 closure sources, with 0 missing and 0 uncovered.  It verifies
the conditional endpoint proof terms and does not establish the physical TV
domination or the outstanding G2-2 geometric hypotheses.

### 2026-09-23 Jacobian/TV/density full replay

`lake build FlowAArchitectureProofs` passed at 9,632 jobs after the latest
registered interface and falsification atoms.  The boundary checked 13,028
VPSP declarations; the source-boundary script and `git diff --check` passed.
Snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_jacobian_tv.json` records 498
cited and 982 closure sources, with 0 missing or uncovered.  These checks do
not promote R7 or G2-2: their physical-coordinate and Jacobian premises are
still explicitly open.

### 2026-09-23 R7 physical-posterior coordinate-TV interface registration (focused only)

`R7PhysicalPosteriorCoordinateTVBridge20260923.lean` was independently
semantically reviewed and added to `FlowAArchitectureProofs` and to
`NSRTrustedBoundary.lean`.  Focused `lake env lean` compilation passed after
registration; its two axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`.  No global Lake build,
trusted-boundary replay, source-boundary script, or coverage snapshot is
claimed in this entry.  The result requires the literal physical-coordinate
L1 identity `∫ |p_n-q_n| dmu = 2 * postRootTailMass(n,T)/Z_n`; it does not
prove that identity, define the R7 posterior/candidate laws, or establish a
coordinate pushforward/Jacobian formula.  Accordingly it is conditional
infrastructure only and does not change R7's `priority_unverified` status or
supply a Q2-ready posterior-TV theorem.

### 2026-09-23 G2-2 fixed-anchor local slice-charge registration (focused only)

`G2_2FixedRankLocalSliceChargeComposition20260923.lean` was semantically
reviewed and added to both `FlowAArchitectureProofs` source lists and
`NSRTrustedBoundary.lean`. Focused `lake env lean` compilation, the targeted Lake module build (2,986 dependency jobs), and its axiom
report passed with only `propext`, `Classical.choice`, and `Quot.sound`; no
`sorry`/`sorryAx` occurs in the module. No global Lake build, trusted-boundary
replay, source-boundary script, or coverage snapshot is claimed here. The
result still requires literal local-floor containment, nonempty intersection,
dimension, and Hausdorff-area certificates, so it provides no Q2-ready NSR-S
claim and leaves G2-2 `in_progress`.

### 2026-09-23 R7 weighted physical-coordinate L1 transport registration (focused only)

`R7PhysicalCoordinateL1MapTransport20260923.lean` was independently reviewed
and added to `FlowAArchitectureProofs` and `NSRTrustedBoundary.lean`. Focused
compilation and its Lake module build passed; each of its four axiom reports
contains only `propext`, `Classical.choice`, and `Quot.sound`. The refreshed
trusted-boundary source replay checked 13,032 VPSP declarations, and the
source-boundary script passed. No global `FlowAArchitectureProofs` replay or
coverage snapshot is claimed here. The result is conditional infrastructure:
its physical L1/half-L1 endpoint requires a measured coordinate transport,
including an explicit weighted pushforward for the Jacobian/RN case, an a.e.
density discrepancy formula, and the coordinate tail identity. It neither
defines nor proves the R7 posterior/candidate laws, their probability status,
or a posterior-TV convergence theorem.

### 2026-09-23 G2-2 Jacobian-weighted transport registration (focused only)

`G2_2JacobianWeightedLinearTransport20260923.lean` was independently reviewed
and registered in both `FlowAArchitectureProofs` lists and the trusted-boundary
imports.  Focused compilation passed and its four axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorry` or `sorryAx` occurs
in the module.  No global Lake build, trusted-boundary replay, source-boundary
script, or coverage snapshot is reported here.  The atom retains the
cross-type calibration premise `Measure.map e volume = κ`; it does not prove
that the G2-2 derivative equivalence pushes volume to the selected
normal×tangent product measure.  It therefore does not alter G2-2's
`in_progress` disposition or support a manuscript completion claim.
### 2026-09-23 weighted transport and coordinate-map full replay

After the three registrations, `lake build FlowAArchitectureProofs` passed at
9,635 jobs.  The trusted boundary checked 13,037 VPSP declarations; the
source-boundary script, `sorry` scan, and `git diff --check` passed.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_weighted_transport.json` records 501
cited and 985 closure sources with 0 missing and 0 uncovered.  The replay
does not establish cross-type RN calibration, allocation containment, or a
physical R7 posterior-TV theorem.

### 2026-09-23 R7 square/sign joint-law interface registration (focused only)

`R7SquareSignJointLawTransport20260923.lean` was independently reviewed and
registered in `FlowAArchitectureProofs` and `NSRTrustedBoundary.lean`.  The
focused source replay, targeted Lake module build (8,767 dependency jobs),
and registered trusted-boundary import replay (13,057 declarations) passed;
its five printed theorem reports use only `propext`, `Classical.choice`, and
`Quot.sound`.  No global `FlowAArchitectureProofs` replay, source-boundary
script, or audit-coverage snapshot is asserted here.

The module is conditional infrastructure for a two-to-one square coordinate:
it defines the measurable `(x,y) ↦ ((x^2, sign x),y)` joint map and requires a
literal weighted pushforward/joint-law equality before it can transport L1.
It does not define the active R7 posterior or head-renormalized candidate,
prove the per-branch `t^(-1/2)` density, account for all RN/Jacobian factors,
remove the zero sign branch, or prove the candidate discrepancy equals the
post-root tail.  It provides no Q2-ready posterior-TV, originality, or
submission result; R7 remains `priority_unverified`.
### 2026-09-23 RN/localization/joint-law full replay

`lake build FlowAArchitectureProofs` passed at 9,638 jobs.  The trusted
boundary checked 13,057 declarations, and the source-boundary script,
`sorry` scan, and `git diff --check` passed.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_rn_jointlaw.json` records 504 cited and
988 closure sources with 0 missing and 0 uncovered.  This does not establish
the cross-type product-measure calibration or R7's concrete joint-posterior
and physical-TV requirements.

### 2026-09-23 G2-2 normal–tangent calibration focused registration

`G2_2NormalTangentProductHausdorffCalibration20260923.lean` was semantically
reviewed and registered in both FlowA source lists and the trusted-boundary
imports. Focused compilation and its targeted Lake build passed (2,968 jobs);
all three axiom reports contain only standard Lean axioms. No global
FlowA/trusted-boundary replay, source-boundary script, or coverage snapshot
is asserted in this entry. The result is a fixed-base rectangle calibration,
not a nonlinear allocated-cell product disintegration, and therefore does
not alter G2-2's `in_progress` status or establish manuscript readiness.
### 2026-09-23 area, branch-model, and rectangle-calibration full replay

`lake build FlowAArchitectureProofs` passed at 9,641 jobs.  The trusted
boundary checked 13,099 declarations; the source-boundary script, `sorry`
scan, and `git diff --check` passed.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_area_branch_rectangles.json` records
507 cited and 991 closure sources with 0 missing and 0 uncovered.  It does
not establish a nonlinear G2-2 product disintegration or a concrete R7
posterior/TV theorem.


### 2026-09-23 R7 branch-joint common-measure model registration (focused only)

`R7BranchJointPosteriorCommonMeasure20260923.lean` was independently reviewed and registered in `FlowAArchitectureProofs` and `NSRTrustedBoundary.lean`. Focused `lake env lean Research/NoiseSelectedRectification/R7BranchJointPosteriorCommonMeasure20260923.lean` compilation, targeted Lake module build (8,768 dependency jobs), and the registered trusted-boundary import replay (13,113 VPSP declarations) passed; its three axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`/`sorryAx`. No global Lake build, source-boundary script, or coverage snapshot is claimed here.

The registered result is common-normalizer density algebra on a supplied `Bool × X` measure, not an R7 posterior construction. It retains every needed physical instantiation condition: actual posterior/candidate identification and probability status; measure construction; weighted square/sign joint law including two branches, zero branch, `t^(-1/2)`, and normal RN/Jacobians; and the raw L1/tail equality. Accordingly it supplies no Q2-ready R7 posterior-TV claim and leaves R7 `priority_unverified`.
### 2026-09-23 disintegration, branch-TV, and positive-area full replay

`lake build FlowAArchitectureProofs` passed at 9,644 jobs.  The trusted
boundary checked 13,117 declarations; the source-boundary script, `sorry`
scan, and `git diff --check` passed.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_disintegration_tv_area.json` records
510 cited and 994 closure sources with 0 missing and 0 uncovered.  The
conditional COV, tangent-ball, and R7 joint-law inputs remain open.

## 2026-09-23 — R7 finite two-branch common-measure focused replay

Focused check:

```sh
lake env lean Research/NoiseSelectedRectification/R7FiniteTwoBranchCommonMeasureBridge20260923.lean
rg -n '\\bsorry\\b|sorryAx' Research/NoiseSelectedRectification/R7FiniteTwoBranchCommonMeasureBridge20260923.lean
```

passed. Its theorem-level axiom output is limited to `propext`,
`Classical.choice`, and `Quot.sound`. The artifact is registered in the Lean
library and trusted-boundary import list, but this entry records no global
replay. Reproduction supports only the explicit integrability-conditional,
fixed `Bool × Euclidean` common-measure normalization result described in
`R7_FINITE_TWO_BRANCH_COMMON_MEASURE_BRIDGE_AUDIT_20260923.md`; it does not
reproduce an R7 physical posterior or TV/tail theorem.
### 2026-09-23 exact-preimage, two-branch, and tangent-ball full replay

`lake build FlowAArchitectureProofs` passed at 9,647 jobs.  The trusted
boundary checked 13,139 declarations; source-boundary, `sorry` scan, and
`git diff --check` passed.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_preimage_tangentball.json` records 513
cited and 997 closure sources with 0 missing and 0 uncovered.  The remaining
G2-2 COV/RN and canonical-child occupancy requirements, and R7 nonlinear
physical-law requirements, are unchanged.

## 2026-09-23 — aligned canonical-child tangent-ball charge focused replay

`G2_2AlignedCanonicalChildTangentBallCharge20260923.lean` was registered after a semantic review. Focused Lean compilation and targeted `lake build Research.NoiseSelectedRectification.G2_2AlignedCanonicalChildTangentBallCharge20260923` passed (8,841 jobs); the theorem axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`. The registered import is replayed through `scripts/NSRTrustedBoundary.lean`; no global FlowA build, source-boundary script, or coverage snapshot is asserted in this focused entry.

The certificate is conditional on exact canonical-child image alignment, positive tangent-ball occupancy in that image, normal-Gram density/area facts, and relative density-floor containment. These do not hold by the current NSR-S hypotheses. It gives no Q2 manuscript theorem or parent G2-2 completion claim.

## 2026-09-23 — R7 scalar square-Gaussian coordinate focused replay

```sh
lake env lean Research/NoiseSelectedRectification/R7ScalarSquareGaussianCoordinate20260923.lean
lake build Research.NoiseSelectedRectification.R7ScalarSquareGaussianCoordinate20260923
rg -n '\\bsorry\\b|sorryAx' Research/NoiseSelectedRectification/R7ScalarSquareGaussianCoordinate20260923.lean
```

All checks passed; the registered target build replayed 8,768 jobs and the
five theorem axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`. This replay establishes only the scalar positive-branch square
COV, its Gaussian half-mass, and the reflected negative scalar half-mass
recorded in `R7_SCALAR_SQUARE_GAUSSIAN_COORDINATE_AUDIT_20260923.md`. It does
not reproduce a full sign-tagged map-measure equality, an R7 physical
posterior, or a TV/tail theorem; no global replay is claimed.
### 2026-09-23 aligned-charge and scalar-square full replay

`lake build FlowAArchitectureProofs` passed at 9,650 jobs.  The trusted
boundary checked 13,157 declarations; source-boundary, `sorry` scan, and
`git diff --check` passed.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_aligned_square.json` records 516 cited
and 1,000 closure sources with 0 missing and 0 uncovered.  It does not derive
canonical-child alignment or a full sign-labelled R7 physical posterior.

## 2026-09-23 — R7 full sign-labelled scalar square COV focused replay

```sh
lake env lean Research/NoiseSelectedRectification/R7FullSignSquarePushforward20260923.lean
lake build Research.NoiseSelectedRectification.R7FullSignSquarePushforward20260923
rg -n '\\bsorry\\b|sorryAx' Research/NoiseSelectedRectification/R7FullSignSquarePushforward20260923.lean
lake env lean scripts/NSRTrustedBoundary.lean
git diff --check
```

All checks passed.  The registered target build replayed 8,769 jobs and the
trusted-boundary import replay checked 13,161 VPSP declarations.  The four
exported theorem axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`.  This evidence reproduces only the two explicit nonzero scalar
branch integrals and their Gaussian normalizer.  It does not reproduce an
arbitrary-Borel `Measure.map` equality, a zero-fibre statement, a
normal-coordinate Jacobian/RN law, or an R7 physical posterior-TV theorem;
no global architecture replay is asserted.
### 2026-09-23 weighted-COV, interior-charge, and full-sign replay

`lake build FlowAArchitectureProofs` passed at 9,653 jobs.  The trusted
boundary checked 13,165 declarations; source-boundary, `sorry` scan, and
`git diff --check` passed.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_weighted_interior_fullsign.json`
records 519 cited and 1,003 closure sources with 0 missing and 0 uncovered.
The replay does not instantiate the weighted global COV or R7's physical
posterior/measure-map obligations.

## 2026-09-23 — R7 finite measure-map bridge focused replay

```sh
lake env lean Research/NoiseSelectedRectification/R7MeasureMapFromIntegrals20260923.lean
lake build Research.NoiseSelectedRectification.R7MeasureMapFromIntegrals20260923
lake env lean scripts/NSRTrustedBoundary.lean
rg -n '\\bsorry\\b|sorryAx' Research/NoiseSelectedRectification/R7MeasureMapFromIntegrals20260923.lean
git diff --check
```

All checks passed. The registered target build replayed 8,770 jobs and the
trusted-boundary import replay checked 13,166 VPSP declarations. The sole
exported theorem reports only `propext`, `Classical.choice`, and `Quot.sound`.
It proves a finite-total-mass, all-measurable-indicators bridge from real
Bochner COV to `Measure.map`; it does not reproduce a full sign-square
pushforward, finite-window construction, zero-fibre null certificate,
normal RN factor, R7 posterior law, or TV/tail result. No global architecture
replay is asserted.

## 2026-09-23 — G2-2 finite linear weighted product calibration (focused replay)

`G2_2FiniteLinearSubclassWeightedProductCOV20260923.lean` registers the finite-dimensional linear subclass in which the global and restricted normal×tangent weighted COV are derived from the actual Haar pushforward. The focused compile, targeted module build, trusted-boundary import replay, and axiom reports establish only this frozen-derivative calibration. They do not reproduce a nonlinear inverse-COV/physical-density factorization, a physical posterior mass theorem, a tube/charge bound, or a manuscript-level G2-2 claim; no global replay is asserted.
### 2026-09-23 frozen-linear COV, raw-source, and finite-map full replay

`lake build FlowAArchitectureProofs` passed at 9,657 jobs.  The trusted
boundary checked 13,181 declarations; source-boundary, `sorry` scan, and
`git diff --check` passed.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_linear_rawsource_map.json` records 523
cited and 1,007 closure sources with 0 missing and 0 uncovered.  The nonlinear
physical-density and finite-indicator COV instantiations remain open.


## 2026-09-23 — frozen Haar/live-density focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G2_2FrozenHaarGaussianDensityMatch20260923.lean
lake build Research.NoiseSelectedRectification.G2_2FrozenHaarGaussianDensityMatch20260923
lake env lean scripts/NSRTrustedBoundary.lean
rg -n '\bsorry\b|sorryAx' --glob '*.lean' Research/NoiseSelectedRectification/G2_2FrozenHaarGaussianDensityMatch20260923.lean
git diff --check
```

The focused source compile and registered target build passed (8,793 jobs);
the trusted-boundary import replay checked 13,192 declarations. Its three
exports use only `propext`, `Classical.choice`, and `Quot.sound`. This replay
reproduces a frozen-Haar density rewrite and a conditional refined physical
mass-to-product-volume identity. It does not reproduce a separable
normal×tangent density, a normal tube or slice-charge bound, a tail theorem,
or a manuscript-level NSR-S result. No global architecture replay is claimed.
### 2026-09-23 frozen-density, overlap, and finite-map full replay

`lake build FlowAArchitectureProofs` passed at 9,659 jobs.  The trusted
boundary checked 13,192 declarations; source-boundary, `sorry` scan, and
`git diff --check` passed.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_frozen_density_overlap.json` records
525 cited and 1,009 closure sources with 0 missing and 0 uncovered.  This
does not factor the frozen product density, justify raw-overlap reassembly,
or instantiate finite R7 indicator COV.

## 2026-09-23 — R7 finite positive-branch map focused replay

```sh
lake env lean Research/NoiseSelectedRectification/R7FinitePositiveBranchMap20260923.lean
lake build Research.NoiseSelectedRectification.R7FinitePositiveBranchMap20260923
lake env lean scripts/NSRTrustedBoundary.lean
rg -n '\bsorry\b|sorryAx' Research/NoiseSelectedRectification/R7FinitePositiveBranchMap20260923.lean
git diff --check
```

The focused source compile and registered target build passed (8,771 jobs); the
trusted-boundary import replay checked 13,203 declarations. `map_square_eq_target_of_finite` has only `propext`, `Classical.choice`, and
`Quot.sound`.  This reproduces a Borel-window positive-branch `Measure.map`
equality only under explicit finite source/target assumptions.  It does not
reproduce interval finiteness, a full two-branch law, zero-fibre treatment,
or an R7 physical-posterior claim.  No global FlowA replay is claimed.
### 2026-09-23 coupled-tube and finite-positive-map full replay

`lake build FlowAArchitectureProofs` passed at 9,661 jobs.  The trusted
boundary checked 13,203 declarations; source-boundary, `sorry` scan, and
`git diff --check` passed.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_coupled_tube_finite_map.json` records
527 cited and 1,011 closure sources with 0 missing and 0 uncovered.  Neither
the G2-2 geometric conditions nor R7 concrete interval finiteness is implied.

## 2026-09-23 — R7 finite `Icc` positive-branch focused replay

```sh
lake env lean Research/NoiseSelectedRectification/R7IccFinitePositiveBranch20260923.lean
lake build Research.NoiseSelectedRectification.R7IccFinitePositiveBranch20260923
rg -n '\bsorry\b|sorryAx' Research/NoiseSelectedRectification/R7IccFinitePositiveBranch20260923.lean
git diff --check
```

All listed focused checks passed; the registered target build completed 8,772
jobs. Its source/target finiteness lemmas and `Icc` map theorem report only
`propext`, `Classical.choice`, and `Quot.sound`. This reproduces a positive
closed interval bounded away from zero only; it does not reproduce any
whole-half-line, sign-labelled, physical-posterior, tail, or TV claim. No
global FlowA replay is asserted.


### 2026-09-23 — convergence replay

After registration of the finite positive-window R7 square transport, the
current worktree replayed at 9,664 FlowA jobs and 13,232 trusted-boundary
declarations.  Citation/import coverage was 530 / 1,014 with zero missing or
uncovered sources; `git diff --check` passed.  The exact-family R7 manuscript
compiled twice to a 24-page PDF, but its appendix has 20 `Overfull \hbox`
diagnostics and unresolved citation TODO markers.  This records a reviewable
draft build, not a clean submission artifact.  See
`R7_CONVERGENCE_SUBMISSION_GATE_AUDIT_20260923.md`.


### 2026-09-23 — R7 clean review-draft build

`manuscript/r2_beta_phase/log_tail_main.tex` passed two `pdflatex` runs to a
24-page A4 PDF.  The current log has no `[TODO: cite]`, undefined-reference,
LaTeX-warning, or overfull-box diagnostic.  SHA-256:
`40d279f40836f5f7459fb4ce1b9faccde6198de3eb996f524b2b2fcb991efdb2`.
The detailed command record is `R7_MANUSCRIPT_CONVERGENCE_BUILD_20260923.md`.
This improves draft reproducibility and does not establish Q2 submission
readiness.


### 2026-09-23 — R7 scalar physical-object registration replay

After registering `R7ScalarPhysicalPosteriorObjects20260923.lean`, the full
tree replay passed at 9,665 FlowA jobs and 13,237 trusted-boundary
declarations; coverage was 531 cited / 1,015 import-closure sources with zero
missing or uncovered.  The module names and proves measurable the exact
scalar manuscript raw density and square/sign/rescaled-normal coordinate.
It does not prove product-measure normalization or weighted COV, so it does
not change R7's submission disposition.

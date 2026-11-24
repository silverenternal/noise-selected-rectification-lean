# G0 reproducibility log

> **Scope correction (2026-09-24).** Entries concerning the original JMAA,
> R4/R7, manuscript builds, or QTDS are preceding-stage reproducibility
> history. They do not contribute to completion, novelty, or submission
> readiness of the active second-stage N1/G2 paper. The authoritative active
> baseline is the latest entry explicitly labelled `second-stage` below.

## Archived preceding-stage replay (2026-09-24, canonical uniform-TV closure)

From the repository root, the newly registered R4 probability/setwise-TV and
R7 root-selection/physical-escape/setwise-TV chain passed its target builds.
The matching global checks completed with:

```text
bash scripts/check_nsr_trusted_boundary.sh
  # passed: no sorry, custom axiom, or opaque project source
lake env lean scripts/NSRTrustedBoundary.lean
  # NSR transitive trusted boundary checked 15267 VPSP declarations
python3 scripts/NSRAuditCoverage.py --output \
  Research/NoiseSelectedRectification/todo/\
NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_uniform_tv_closure.json
  # 565 cited / 1276 import closure / 0 missing / 0 uncovered
git diff --check
  # exit 0
```

The checked new declarations report only `propext`, `Classical.choice`, and
`Quot.sound`. This is an archived preceding-stage reproducibility baseline. It proves only the
registered declarations, including the G2 footprint middleware and the R7
canonical actual-posterior uniform-TV limit, at their stated hypotheses and does not establish
priority, comparator completeness, journal rank, submission readiness, or the
general G1–G4 programme.

Recorded 2026-09-12 from commit `2825f90077feeaa2dc9e02c40b3291dd60ff588a`.

## Checks that passed

- `python3 figures/build_fibre_selection_figure.py --language en` — exit 0.
- `python3 figures/build_fibre_selection_figure.py --language zh` — exit 0.
- `cd manuscript/en && pdflatex -interaction=nonstopmode -halt-on-error main.tex` — exit 0; 16-page PDF produced.
- `cd manuscript/zh && xelatex -interaction=nonstopmode -halt-on-error main.tex` — exit 0; 14-page PDF produced.

The figure commands emitted only the expected Matplotlib cache-directory warning.
The LaTeX runs emitted rerun/cross-reference warnings but no fatal errors.

## Lean environment setup and build

The formal project is the repository root one level above `Research/`, which
contains `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` (`v4.32.1`),
`FlowAArchitectureProofs.lean`, and `scripts/NSRTrustedBoundary.lean`. The
pinned toolchain and dependencies were installed with `lake build` from that
root. After compiling the initially omitted formal dependency chain
(`FiniteTransport`, `Counterexamples`, `FiniteBranching`, `DimensionCollapse`,
`RestrictedTree`, `FiniteBranchStability`, and `EntropicBranchWall`), the
complete command finished successfully:

```text
lake build                 # EXIT 0; Build completed successfully (9129 jobs)
lake env lean scripts/NSRTrustedBoundary.lean
                            # EXIT 0; checked 9692 VPSP declarations
```

The trusted-boundary output contained only the accepted Lean dependencies
`propext`, `Classical.choice`, and `Quot.sound`; no project `sorryAx` was
reported. G0-2 therefore passes for the configured clean checkout.

## Independent rerun during the 00→05 audit

On 2026-09-12, a fresh `lake build` from the repository root again exited 0
with `Build completed successfully (9129 jobs)`. This rerun was performed
while local G1/G2 atoms were being audited in parallel; it did not promote any
downstream research row.

The corresponding fresh trusted-boundary command
`lake env lean scripts/NSRTrustedBoundary.lean` also exited 0 and reported
`NSR transitive trusted boundary checked 9692 VPSP declarations`.

## Integrated neighborhood/envelope proof update

After adding `P2NSRSAreaSqueezeNeighborhood.lean` and
`P2BareCellEnvelope.lean`, the default-library roots and transitive boundary
imports were extended to include them and the four earlier Gram/compact-cell
modules (which previously had focused checks only).

The final commands from the repository root completed:

```text
lake build                                # exit 0; 9135 jobs
lake env lean scripts/NSRTrustedBoundary.lean
                                          # exit 0; 9776 VPSP declarations
```

Captured output:
`/tmp/nsr-envelope-neighborhood-build.log` and
`/tmp/nsr-envelope-neighborhood-boundary.log`.
The boundary reports no unexpected axiom; the new declarations' focused
reports list only `propext`, `Classical.choice`, `Quot.sound`.
Historical `9129`/`9692` counts above describe the earlier checkout, not the
current expanded import graph. This build update does not promote G1–G4.

## Current full-build refresh (2026-09-13)

From the Lake root, `lake build` completed successfully with **9136 jobs**.
This is a fresh build check after the recovered-source and local-integrability
artifacts were added. The matching command
`lake env lean scripts/NSRTrustedBoundary.lean` also
completed successfully and checked **9819 VPSP declarations**; its output is
captured at `/tmp/nsr-boundary-20260913.log`.  No downstream gate is promoted
by these reproducibility checks alone.

## Exact local area integration (2026-09-13)

After registering the new fixed-chart area, image-measure, gluing, moving
weight and Gaussian obstruction modules, `lake build` reached terminal
exit 0 with **9145 jobs** (session 64855). The explicitly expanded
`lake env lean scripts/NSRTrustedBoundary.lean` reached exit 0 and checked
**9895 VPSP declarations** (session 42624). Logs:
`/tmp/nsr-area-integration-build-20260913.log` and
`/tmp/nsr-area-integration-boundary-20260913.log`.
These checks include the newly required actual inverse-slice area theorem;
they do not close the separate global geometric/posterior gates.

## Current full-tree replay (2026-09-14)

From the repository root, the current default library replay completed:

```text
lake build FlowAArchitectureProofs
                              # EXIT 0; Build completed successfully (9263 jobs)
lake env lean scripts/NSRTrustedBoundary.lean
                              # EXIT 0; checked 11152 VPSP declarations
python3 scripts/NSRAuditCoverage.py --output \
  Research/NoiseSelectedRectification/todo/N6_INTRINSIC_R2_COVERAGE_SNAPSHOT_20260914.json
                              # 135 cited sources, 578 import-closure sources,
                              # 0 missing, 0 uncovered
```

The build emitted existing Lean linter warnings but no error. The trusted
boundary accepted only `propext`, `Classical.choice`, and `Quot.sound` for
the guarded project declarations. This confirms current reproducibility; it
does not promote any G1--G4 research gate.

## Current full-tree replay (2026-09-15)

After registration of `P2NSRSEuclideanChartTransition.lean`, a fresh command
from the Lake root completed with terminal exit 0:

```text
lake build                 # Build completed successfully (9274 jobs)
```

The final registered module was
`Research.NoiseSelectedRectification.P2NSRSEuclideanChartTransition`; its
four declarations report only `propext`, `Classical.choice`, and
`Quot.sound`.  The matching focused trusted-boundary replay
`lake env lean scripts/NSRTrustedBoundary.lean` checked 11194 `VPSP`
declarations.  These figures supersede the prior 9271-job full-tree count
for the current source graph.  They are reproducibility evidence only and do
not resolve a G1--G4 mathematical obligation.

## Registered least-index obstruction replay (2026-09-15)

After registering `P2FiniteLeastIndexAllocationObstruction.lean`, the focused
module command

```text
lake env lean Research/NoiseSelectedRectification/P2FiniteLeastIndexAllocationObstruction.lean
```

completed with only `propext`, `Classical.choice`, and `Quot.sound` for its
four declarations. The current registered trusted-boundary command
`lake env lean scripts/NSRTrustedBoundary.lean` completed with **11205**
`VPSP` declarations. This is a focused replay after the 9274-job full-tree
build, not a new full-tree count; it records a finite obstruction only and
does not close G1-2/G2-2.

## Current full-tree replay after allocation registration (2026-09-15)

From the Lake root, a subsequent complete command completed with terminal
exit 0:

```text
lake build                 # Build completed successfully (9275 jobs)
```

This supersedes the 9274-job full-tree count and includes the registered
least-index obstruction source. The 11205-declaration trusted-boundary replay
above remains the matching focused boundary evidence. The full build remains
reproducibility evidence only and does not promote a G1--G4 mathematical gate.

## Independent 00→05 gate-audit-2 snapshot (2026-09-16)

The 2026-09-15 21:15 audit recorded in
`00_05_GATE_AUDIT2_20260915_2115.md` reports that the
`lake env lean scripts/NSRTrustedBoundary.lean` command from the Lake root
checked **11,954 VPSP declarations** in the registered trusted-boundary
closure, with focused replays for `R7LogTailScalarIntegrableRegime.lean`,
`P2NSRSCanonicalSliceExactAssembly.lean`, and
`R7GeneralMatrixSoftCutoffSpectral.lean` printing only `propext`,
`Classical.choice`, and `Quot.sound`.  The matching
`python3 scripts/NSRAuditCoverage.py` invocation captured
**240 cited Lean sources, 688 local sources in the import closure,
0 missing, 0 uncovered**.

The two audit snapshots are
`Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260915.json`
and
`Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260915_audit2.json`,
both recorded with the corresponding `lean_citation_count`,
`unique_cited_sources`, `local_import_closure_size`, `missing_cited_files`,
and `uncovered_cited_sources` fields.  The audit also flagged the older
`11,947` counts in `00_05_PROGRESS_AUDIT_20260915.md` (line 258) and
`00_05_CURRENT_GATE_RECONCILIATION_20260914.md` (G0-2 evidence, line 12) as
now stale by seven declarations and recommended a synchronized edit.

This run reproduces the earlier
`N6_GEOMETRIC_BRIDGES_FINAL_BUILD_20260913.log` `Build completed successfully
(8783 jobs)` record under a wider import closure: the trusted-boundary replay
now enumerates 11,954 `VPSP` declarations against the same trusted Lean
axioms, confirming that the reproduction is in the same axiom surface and
in a strictly larger source graph.  No downstream gate is promoted by these
reproducibility checks alone.

## Phase 00/01 evidence and G2 middleware replay (2026-09-24)

The command

```text
python3 scripts/NSRPhase00_01Audit.py --output Research/NoiseSelectedRectification/todo/NSR_PHASE00_01_AUDIT_SNAPSHOT_20260924.json
```

completed with exit 0 and reproduced the frozen-package identity.  Its JSON
keeps submission, source availability, and priority as separate non-passed
fields.  A fresh focused build of
`Research.NoiseSelectedRectification.G2_2AffineBaseFootprintAreaChargeMiddleware20260924`
also completed with exit 0 after registration.  This proves only the typed
area-to-charge middleware; the same-child measured transport remains open.
## 2026-09-24 affine Jacobian / selected-window / Watanabe replay

- `lake build FlowAArchitectureProofs`: passed, 9,928 jobs.
- `bash scripts/check_nsr_trusted_boundary.sh`: passed.
- `lake env lean scripts/NSRTrustedBoundary.lean`: passed, 15,304 `VPSP`
  declarations; only `propext`, `Classical.choice`, and `Quot.sound` occur.
- `python3 scripts/NSRAuditCoverage.py --output
  Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_next.json`:
  565 cited / 1,278 import-closure sources / 0 missing / 0 uncovered.
- `python3 scripts/NSRPhase00_01Audit.py --output
  Research/NoiseSelectedRectification/todo/NSR_PHASE00_01_AUDIT_SNAPSHOT_20260924.json`:
  frozen package passed; Watanabe 2022 PDF/text hashes passed; its
  singular-learning row is `passed_scoped`; priority and submission remain
  unverified.
- `git diff --check`: passed.

This replay registers the affine actual-tangent Jacobian and the
selected-square anchored-window criterion. It does not close the same-label
physical-base containment, generic G2, G1-2, priority, or submission gates.
## 2026-09-24 final common-certified-square replay

- `lake build FlowAArchitectureProofs`: passed, 9,931 jobs.
- trusted-boundary shell check: passed.
- direct trusted-boundary replay: 15,362 `VPSP` declarations, standard
  `propext` / `Classical.choice` / `Quot.sound` only.
- coverage snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_next.json`:
  565 cited / 1,281 closure / 0 missing / 0 uncovered.
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This supersedes the earlier same-day 9,928-job / 15,304-declaration count.

## 2026-09-24 retained allocation / physical-charge replay

- `lake build FlowAArchitectureProofs`: passed, **9,937 jobs**.
- `bash scripts/check_nsr_trusted_boundary.sh`: passed.
- `lake env lean scripts/NSRTrustedBoundary.lean`: passed, **15,454 VPSP
  declarations**; only `propext`, `Classical.choice`, and `Quot.sound` occur.
- coverage snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_next2.json`:
  **565 cited / 1,287 closure / 0 missing / 0 uncovered**.
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This supersedes the earlier same-day 9,931-job / 15,362-declaration count and
registers the derived affine physical-charge chain, label-zero child
localization, real common-window-retained allocation, selected-source
uniformity obstruction, and final conditional label-zero area closure.

## 2026-09-24 aligned canonical-cell / physical-COV replay

- `lake build FlowAArchitectureProofs`: passed, **9,942 jobs**.
- `bash scripts/check_nsr_trusted_boundary.sh`: passed.
- `lake env lean scripts/NSRTrustedBoundary.lean`: passed, **15,571 VPSP
  declarations**; only `propext`, `Classical.choice`, and `Quot.sound` occur.
- coverage snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_next3.json`:
  **565 cited / 1,292 closure / 0 missing / 0 uncovered**.
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This supersedes the earlier same-day 9,937-job / 15,454-declaration count and
registers the canonical first-child neighbourhood, the aligned first
normal-tube cell, the certified normal-tube charge consumer, the explicit
affine global consumer, full displayed rank-chart coordinate equivariance,
and the same-cell physical inverse-COV theorem.

## 2026-09-24 aligned local normal-tube analytic closure replay

- `lake build FlowAArchitectureProofs`: passed, **9,957 jobs**.
- `bash scripts/check_nsr_trusted_boundary.sh`: passed; no sorry, custom axiom,
  or opaque source, and only standard Lean foundations were reported.
- `lake env lean scripts/NSRTrustedBoundary.lean`: passed, **15,761 VPSP
  declarations**; only `propext`, `Classical.choice`, and `Quot.sound` occur.
- coverage snapshot
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_final_local_tube.json`:
  **565 cited / 1,307 closure / 0 missing / 0 uncovered**.
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This supersedes the earlier same-day 9,942-job / 15,571-declaration count and
registers the literal cylinder, projected normal integral, envelope handoff,
C1 refinements, finite selected-inverse determinant, physical/coordinate
integrability, global live-product measurability, and the single-witness final
local normal-tube composition.

## 2026-09-24 affine boundary refinement and one-time reassembly replay

- `lake build FlowAArchitectureProofs`: passed, **9,963 jobs**.
- `bash scripts/check_nsr_trusted_boundary.sh`: passed; no sorry, custom axiom,
  or opaque source was found.
- `lake env lean scripts/NSRTrustedBoundary.lean`: passed, **15,808 VPSP
  declarations**; only `propext`, `Classical.choice`, and `Quot.sound` occur.
- coverage snapshot
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_affine_reassembly.json`:
  **565 cited / 1,313 closure / 0 missing / 0 uncovered**, SHA-256
  `b5e7c04f6835bce0623b91581a6a7081cb9849320cbc1f14aa6e459166ac6c2e`.
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This supersedes the earlier same-day 9,957-job / 15,761-declaration count.  It
registers the child-boundary-refined allocation, the exact same-cross-image
local Gaussian estimate and compact-sandwich consumer, the pair-indexed
one-time ambient reassembly theorem, the translation middleware for canonical
nonescape, and the sharp open-envelope obstruction to deriving a uniform
strip from pointwise openness alone.

## 2026-09-24 affine canonical-certificate source reduction replay

- `lake build FlowAArchitectureProofs`: passed, **9,964 jobs**.
- trusted-source shell check: passed.
- transitive trusted boundary: **15,817 VPSP declarations**, standard Lean
  foundations only.
- coverage: **565 cited / 1,314 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_affine_source_transport.json`,
  SHA-256
  `90904b81bc629138c0bca25d3ee38aa6dc2dec913902d0f005acf4edba767151`.
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This supersedes the immediately preceding 9,963-job / 15,808-declaration
count and registers the exact reduction of full affine certificate transport
to selected strict-IFT source-ball transport.

## 2026-09-24 selected-source and all-index-square obstruction replay

- full registered build: **9,966 jobs**, passed;
- trusted source scan: passed;
- transitive trusted boundary: **15,858 declarations**, standard foundations
  only;
- coverage: **565 cited / 1,316 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_affine_obstructions.json`, SHA-256
  `c82a9b9a486d3722fb341a6170643b5a95532f066c9fd48f2f81ecbd7df519b8`;
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This supersedes the preceding 9,964-job / 15,817-declaration count and
registers the typed chosen-source obstruction, explicit affine global-chart
alternative, all-index positive-square overlap obstruction, ambient ordered
disjointification, and zero-fibre clipping middleware.

## 2026-09-24 explicit affine tube and disjointified-COV replay

- `lake build FlowAArchitectureProofs`: passed, **9,969 jobs**.
- trusted source scan: passed.
- transitive trusted boundary: **15,952 declarations**, standard foundations
  only.
- coverage: **565 cited / 1,319 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_explicit_tube.json`, SHA-256
  `9ca91958ae18b28bfbaa1ef1e81b8b8b57fbdeddc7c33b5d4d7e0ccabf33a8d1`.
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This supersedes the preceding 9,966-job / 15,858-declaration count and
registers the literal-region nonescape/tail middleware, the affine explicit
unit-tube replacement certificate, and the disjointified-square COV and
fibre-preserving coordinate middleware.

## 2026-09-24 fibrewise physical reassembly replay

- `lake build FlowAArchitectureProofs`: passed, **9,972 jobs**.
- trusted source scan: passed.
- transitive trusted boundary: **16,000 VPSP declarations**, standard Lean
  foundations only.
- coverage: **565 cited / 1,322 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_fibrewise.json`, SHA-256
  `ef0efaff07a296aec762d45f6dc23a9168a0f0b0116ba73a4c5ee3eb29c375a3`.
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This supersedes the 9,969-job / 15,952-declaration replay. It registers exact
fibrewise physical pullback and cylinder reassembly, one uniform finite normal
constant, and the pair-indexed direct consumer of the literal one-time ambient
reassembly theorem. The all-pair same-cross-image local-bound producer remains
open.

## 2026-09-24 concrete full-cylinder replay

- `lake build FlowAArchitectureProofs`: passed, **9,978 jobs**.
- trusted source scan: passed.
- transitive trusted boundary: **16,099 VPSP declarations**, standard Lean
  foundations only.
- coverage: **565 cited / 1,328 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_full_cylinder.json`, SHA-256
  `a1c8fd8ef992100feefacb3f3d1ea8efe9044558787f1dba10e9e09e5035bc77`.
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This registers the exact all-pair tangent-base producer, translated-raw
same-cell COV, conditional pair-parent containment, the concrete finite-mass
full cylinder, the coefficient-direction obstruction and its weighted
replacement, and the integrable two-coordinate Gaussian envelope.

## 2026-09-24 coefficient-free weighted intrinsic closure replay

- `lake build FlowAArchitectureProofs`: passed, **9,982 jobs**.
- trusted source scan: passed.
- transitive trusted boundary: **16,150 VPSP declarations**, using only
  `propext`, `Classical.choice`, and `Quot.sound`.
- coverage: **565 cited / 1,332 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_weighted_intrinsic_closure.json`,
  SHA-256
  `edcd21cf342fb5075e617fedca8f525e0a231841b8ed149f5b8301c15404b577`.
- Phase 00/01 replay, Python compilation, and `git diff --check`: passed.

This registers the generic pointwise-weighted same-cross-image reassembly,
the rate-1 tangent Gaussian domination by the literal affine `G_q` density,
the conditional rate-`1/4` physical middleware, and the final coefficient-free
bound for the exact full fixed-window physical cylinder.  The physical weight
is the translated raw affine weight, not the live selected posterior density.

## 2026-09-24 explicit affine probability-law replay

- Registered modules: explicit normalizer, fixed-centre full-cylinder
  exhaustion, translated-raw/live-selected bridge, normalized cylinder
  exhaustion, and live scalar-normalizer middleware.
- `lake build FlowAArchitectureProofs`: passed, **9,987 jobs**.
- `bash scripts/check_nsr_trusted_boundary.sh`: passed.
- `lake env lean scripts/NSRTrustedBoundary.lean`: passed, **16,239 VPSP
  declarations**; only `propext`, `Classical.choice`, and `Quot.sound`.
- Coverage: **565 cited / 1,337 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_affine_probability_law.json`, SHA-256
  `a854cce3eb98400a13ee657737f4731cb35d52a07f4d891fcd01ba9f268201c3`.
- Phase 00/01 audit snapshot SHA-256:
  `baf83a79963ffce5133afc2743c6c235148017246f6c65f3510e0483c4cc7a56`.
- Python compilation and `git diff --check`: passed.
- Semantic boundary: `Z=π` and the cylinder tail statements belong to the
  literal translated-raw affine probability measure.  The live selected law
  is identified only under the explicit nonzero finite constant-correction
  hypothesis.

## 2026-09-24 second-stage affine coordinate-law replay

- Registered modules: normalized joint coordinate law, explicit first
  Gaussian marginal, live-correction realisation, and literal downstream pair
  budget.
- `lake build FlowAArchitectureProofs`: passed, **9,991 jobs**.
- trusted source scan: passed.
- transitive trusted boundary: passed, **16,307 VPSP declarations**; only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Coverage: **565 cited / 1,341 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_affine_coordinate.json`,
  SHA-256
  `2cd705460efbe7734f01c7fc385b499d1174b2fa205ac4028b0fe997e393e0d7`.
- Phase 00/01 audit snapshot SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- Python compilation and `git diff --check`: passed.
- Scope at this snapshot: current second-stage N1/G2 work only; the old
  JMAA/QTDS route is not counted.  The next registered replay refutes
  log-mismatch constancy and keeps the explicit affine law distinct from the
  live selected posterior.

## 2026-09-24 second-stage affine obstruction and marginals replay

- Registered modules: live log-mismatch nonconstancy, normalized intrinsic
  cylinder budget, and explicit second-coordinate Gaussian marginal.
- `lake build FlowAArchitectureProofs`: passed, **9,994 jobs**.
- trusted source scan: passed.
- transitive trusted boundary: passed, **16,341 VPSP declarations**; only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Coverage: **565 cited / 1,344 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_affine_obstruction_marginals.json`,
  SHA-256
  `9c2b949aaa6bca58436aa7e2aef6f77d111b0c627bf2015211195a0d2ee966e8`.
- Phase 00/01 audit snapshot SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- Python compilation and `git diff --check`: passed.
- Scope: second-stage N1/G2 only.  The live constant-correction route is
  refuted on the actual cell; JMAA/QTDS artifacts are historical provenance.

## 2026-09-24 second-stage affine shear/live-interface replay

- Registered modules: variable-correction normalized transport,
  Gaussian-tail intrinsic constraint, and coupled shear product law.
- `lake build FlowAArchitectureProofs`: passed, **9,997 jobs**.
- trusted source scan: passed.
- transitive trusted boundary: **16,382 VPSP declarations**, using only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Coverage: **565 cited / 1,347 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_affine_shear_live_transport.json`,
  SHA-256
  `6200a39f2c61022e0903a7c37c948ffbe3d23b24bd9ba2c8a7a56bf07079a0ab`.
- Phase audit SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- Python compilation and `git diff --check`: passed.
- Scope: current second-stage N1/G2 only; old JMAA/QTDS work is excluded.

## 2026-09-24 second-stage affine live-probability replay

- Registered batch: intrinsic lower certificate; covariance, MGF and exact
  linear Gaussian laws; measurable-subset COV; same-witness normalized and
  probability live-COV compositions.
- `lake build FlowAArchitectureProofs`: passed, **10,012 jobs**.
- trusted source scan: passed.
- transitive trusted boundary: **16,487 VPSP declarations**, using only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Coverage: **565 cited / 1,362 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_affine_live_probability.json`,
  SHA-256
  `13b4c45043f1f9756a2cf036fa10d40ddcabbe8d9cbfe274b13ecd791c49b361`.
- Phase audit SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- Python compilation and `git diff --check`: passed.
- Scope: second-stage N1/G2 only.  Local refined-cell live probability is
  closed; global countable live-posterior assembly remains open.

## 2026-09-24 second-stage global assembly frontier replay

- Registered modules: generic arbitrary-index measure-COV assembly,
  countable C1 refinement-cover obstruction, compact correction mass
  sandwich, and live selected mass sandwich.
- `lake build FlowAArchitectureProofs`: passed, **10,016 jobs**.
- trusted source scan: passed.
- transitive trusted boundary: **16,521 VPSP declarations**, using only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Coverage: **565 cited / 1,366 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_global_assembly_frontier.json`,
  SHA-256
  `6734585777d4220b9af28bb6fe31cf47d58a99d08b5d7d4f6727758546b825c2`.
- Phase audit SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- Scope: second-stage N1/G2 only.  The old JMAA paper and its QTDS transfer
  are preceding-stage work and are excluded from this replay's research and
  readiness claims.

## 2026-09-24 second-stage global middleware replay

- Registered modules: pair-indexed cover-aware C1 repartition and old-centre
  obstruction; direct Gaussian live-tail majorant; countable piecewise-map
  COV assembly.
- `lake build FlowAArchitectureProofs`: passed, **10,019 jobs**.
- trusted source scan: passed.
- transitive trusted boundary: **16,634 VPSP declarations**, using only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Coverage: **565 cited / 1,369 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_global_middleware.json`,
  SHA-256
  `cd2458b65ec66f0093611b7b1343b2e586bfdeef97669db2b2b7abe267764f1d`.
- Phase audit SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- Python compilation and `git diff --check`: passed.
- Scope: current second-stage N1/G2 only; QTDS/JMAA work is excluded.

## 2026-09-24 second-stage Sigma target / pair-centre replay

- Registered: Sigma-tagged target support, concrete dependent-Sigma live
  target, and pair-specific relative-interior centre/atlas middleware.
- `lake build FlowAArchitectureProofs`: passed, **10,022 jobs**.
- trusted source scan: passed; transitive boundary: **16,716 declarations**,
  standard three foundations only.
- Coverage: **565 / 1,372 / 0 / 0**, SHA-256
  `58e40a09765a894c6664ec36c8186a50e63f71223b5f163db29bbd8c746ed4e5`.
- Phase audit SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- `git diff --check`: passed.  Scope is second-stage N1/G2 only.

## 2026-09-24 second-stage global caller / boundary-core replay

- Registered: pair-owned positive witness, canonical relative-interior
  core/boundary middleware, and the conditional global live-posterior caller.
- `lake build FlowAArchitectureProofs`: passed, **10,025 jobs**.
- trusted source scan: passed; transitive boundary: **16,768 declarations**,
  standard three foundations only.
- Coverage: **565 / 1,375 / 0 / 0**, SHA-256
  `da78e2fe006e7aaea9b7fd7bb3b9a4f2771660162043e8c2792df7985e3bc07b`.
- Archival Phase 00/01 snapshot SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- `git diff --check`: passed.  Scope is active second-stage N1/G2 only;
  JMAA/QTDS remains preceding-stage archival work.

## 2026-09-24 second-stage affine boundary-null / a.e.-ownership replay

- Registered: literal affine canonical-boundary `H¹` nullity, generic
  measure-aware a.e. ownership, setwise-core obstruction, and all-child local
  geometry packaging.
- `lake build FlowAArchitectureProofs`: passed, **10,028 jobs**.
- trusted source scan: passed; transitive boundary: **16,867 declarations**,
  standard three foundations only.
- Coverage: **565 / 1,378 / 0 / 0**, SHA-256
  `e41b1d94bc52e349264bd81b0a7aa82c7dfa50084dfdb308b1f9153bac27dfa3`.
- Archival Phase 00/01 snapshot SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- `git diff --check`: passed.  Scope is active second-stage N1/G2 only.

## 2026-09-24 second-stage all-child tube/COV focused replay

- Focused replay passed for the a.e. global caller, countable physical tubes,
  child-independent measure-COV view, exact all-child integral producer, and
  triple-tube owned-restriction bridge.
- The enlarged registered batch full build passed with **10,034 jobs** and the
  trusted boundary checked **17,047 VPSP declarations**, using only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Coverage is **565 / 1,384 / 0 / 0**, SHA-256
  `e5ee6b15fedb1e776073c34c3755104571ecb8cebd06a8123bd41502d8d6aec4`.
- The enlarged batch includes the integral producer, owned bridge, and the
  pair exact-live COV producer.
- Scope is active second-stage N1/G2 only; QTDS/JMAA is excluded.

## 2026-09-24 second-stage refined C1/live owned-global replay

- Registered the refined-family owned-global instantiation and its internal
  positive-component closure.
- `lake build FlowAArchitectureProofs`: passed, **10,041 jobs**.
- Trusted source scan: passed.
- Transitive trusted boundary: **17,222 VPSP declarations**, only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Coverage: **565 cited / 1,391 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_c1_live_owned_global.json`,
  SHA-256
  `4f00a3fe690f1e218c46035dbaf14027e73e1529128b306037c76d3f37addffc`.
- Archival Phase 00/01 integrity snapshot:
  `NSR_PHASE00_01_AUDIT_20260924_second_stage_c1_live_owned_global.json`,
  SHA-256
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- `git diff --check`: passed before this ledger-only append; rerun below.
- Scope is the active second-stage N1/G2 programme only.  QTDS and the former
  JMAA route remain archival preceding-stage work.

## 2026-09-24 second-stage full physical-numerator bridge replay

- Registered the actual/complete Bayesian numerator identity, the exact
  owned-sum equality with its restriction to the refined candidate union,
  the normalized restricted live-COV package, and the positive-complement
  obstruction.
- Whole-numerator promotion remains `in_progress`: it requires
  two-dimensional numerator-a.e. coverage, which does not follow from the
  one-dimensional `H¹` safe-core coverage.
- `lake build FlowAArchitectureProofs`: passed, **10,042 jobs**.
- Trusted source scan: passed; transitive trusted boundary: **17,245 VPSP
  declarations**, only `propext`, `Classical.choice`, and `Quot.sound`.
- Coverage: **565 cited / 1,392 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_full_physical_numerator_bridge.json`,
  SHA-256
  `b647dd60ddb1c1f658e8fc3366f078e45bda0cbfaabdee7f275480e01e7037bf`.
- Archival Phase 00/01 integrity snapshot SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- Scope is the active second-stage N1/G2 programme only.  QTDS and the
  rejected/transferred JMAA paper are preceding-stage archives.

## 2026-09-24 second-stage candidate-complement middleware replay

- Registered the full-numerator decision equivalences, genuine posterior /
  complete-numerator normalization, candidate-complement formulas and decay,
  and the exact near-level containment producer boundary.
- `lake build FlowAArchitectureProofs`: passed, **10,046 jobs** after the
  final containment-boundary registration.
- The preceding snapshot covered **565 / 1,395 / 0 / 0** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_candidate_complement_middleware.json`,
  SHA-256
  `5eb68f71a4810e88d7018356d28222448aa2fdd7b8f19d882cb0468c4065352a`.
- Archival Phase 00/01 snapshot SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- Scope: active second-stage N1/G2 only; QTDS/JMAA is excluded.

## 2026-09-25 second-stage same-allocation finite-noise consumer replay

- Registered `N1CertifiedAllocationFiniteNoiseReassembly20260925.lean` in
  `FlowAArchitectureProofs` and the transitive trusted-boundary audit.
- Focused replay passed; its five printed declarations use only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `lake build FlowAArchitectureProofs`: passed, **10,084 jobs**.
- The result is the conditional global consumer over literal certified cells;
  the exact local same-cell producer remains open.
- Scope: active second-stage N1/G2 only. QTDS, former JMAA, R4 and R7 are
  archived preceding-stage work and count zero here.

## 2026-09-25 second-stage exact producer focused replays

- Focused checks passed for
  `N1GenericFiniteNoiseIntegratedCharge20260925.lean`,
  `N1CertifiedAllocationExactPrincipalProducer20260925.lean`, and
  `N1FixedPivotReplacementSelectorBorel20260925.lean`.
- Printed public theorems depend only on `propext`, `Classical.choice`, and
  `Quot.sound`; no `sorryAx` is present.
- These are active second-stage N1/G2 artifacts only. QTDS, former JMAA, R4
  and R7 contribute zero to the current completion/readiness counts.

## 2026-09-25 second-stage integrated-reassembly aggregate replay

- Registered the finite-noise normal/tangent integration, exact owned
  principal producer, same-allocation consumer, and replacement-selector
  Borel modules.
- `lake build FlowAArchitectureProofs`: passed, **10,087 jobs**.
- Transitive trusted boundary: **17,898 VPSP declarations**, standard three
  foundations only.
- Coverage: **591 cited / 1,437 closure / 0 missing / 0 uncovered**.
- Coverage snapshot SHA-256:
  `d6a19e360b91000b9d29209076e0e4d67d2458647447b3aa56e2ac4cd4b71b48`.
- Phase 00/01 archival replay SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- `jq empty todo.json` and `git diff --check`: passed.
- Scope is active second-stage N1/G2 only; archived preceding-stage artifacts
  are dependency provenance and count zero.

## 2026-09-25 second-stage unconditional replacement-selector replay

- Registered `N1FixedPivotReplacementChartContinuity20260925.lean` and its
  unconditional full-layer/least-index corollaries.
- `lake build FlowAArchitectureProofs`: passed, **10,088 jobs**.
- Transitive trusted boundary: **17,913 VPSP declarations**, standard three
  foundations only.
- Coverage: **591 cited / 1,438 closure / 0 missing / 0 uncovered**.
- Coverage snapshot SHA-256:
  `c1db18a4c99e7efcceb7c2412de2e93e8dbe29392aa6221c0f759df45dfc25dc`.
- Phase 00/01 archival replay SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- `jq empty todo.json` and `git diff --check`: passed.
- Scope is active second-stage N1/G2 only; preceding-stage work counts zero.

## 2026-09-25 second-stage moving-source/projection focused registration

- Registered `P2NSRSFixedPivotRangeProjection20260925.lean`,
  `N1MovingCentreQuantitativeSource20260925.lean`,
  `N1MovingCentreContinuousRadiusCriterion20260925.lean`, and
  `N1GenericClosedGridDerivativeOscillation20260925.lean` once each in the
  build and trusted-boundary registries.
- Both focused Lean replays passed. Printed exported declarations use only
  `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` is reachable.
- The fixed-pivot atom now proves the exact Cramer-projector/orthogonal-
  projection identity and closes genuine projection continuity. The source
  atoms prove the pointwise-source obstruction and the exact joint-open-graph
  criterion for a continuous radius. The derivative atom derives the missing
  closed-grid modulus and stable lower singular bounds from `C²`.
- The last aggregate baseline remains **10,070 jobs**, **17,633 trusted
  declarations**, and **574 / 1,420 / 0 / 0** coverage until a new full replay
  is run; these focused registrations are not included in those counts.
- Scope: active second-stage N1/G2 only. QTDS, transferred JMAA, R4 and R7
  contribute zero.

## 2026-09-25 second-stage projection/derivative aggregate replay

- Registered and replayed the unconditional fixed-pivot Cramer/orthogonal
  projection identification, the continuous inner-radius criterion, and the
  C2-derived closed-grid derivative-oscillation module.
- `lake build FlowAArchitectureProofs`: passed, **10,074 jobs**.
- Transitive trusted boundary: **17,706 VPSP declarations**, with the new
  exported theorems using only `propext`, `Classical.choice`, and
  `Quot.sound`.
- Coverage: **578 cited / 1,424 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260925_second_stage_n1_projection_derivative.json`.
- Coverage SHA-256:
  `6a043c6825db0e2930aec40423ba9e81d26ee67796206422c02bfc10aac70984`.
- Phase 00/01 archival SHA-256:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- `jq empty todo.json` and `git diff --check`: passed.
- Scope: active second-stage N1/G2 only. Dependency replay of archived modules
  contributes zero to current completion, novelty, or readiness.

## 2026-09-25 second-stage determinant/finite-noise focused registration

- Registered `N1FixedPivotCanonicalDeterminantContinuity20260925.lean`,
  `N1GenericStrengthenedCoordinateInjectivity20260925.lean`,
  `N1GenericNormalGramQuantitativeComparison20260925.lean`, and
  `N1GenericFiniteNoiseGramCaller20260925.lean`,
  `N1GenericStrengthenedActualRectangleContainment20260925.lean`,
  `N1GenericRelativeNormalMultiplierClosure20260925.lean`, and
  `N1FixedPivotCanonicalDeterminantIdentification20260925.lean`,
  `N1FixedPivotFixedGridBorelClosure20260925.lean`, and
  `N1MovingCentreQuantitativeReplacementChart20260925.lean` once each.
- Focused checks passed with only `propext`, `Classical.choice`, and
  `Quot.sound` in the printed boundaries.
- Fixed-pivot determinant continuity is fully closed by the block identity;
  the forward-coordinate multiplier formula, Gaussian ratio and forward Gram
  perturbation are closed; the forward/frozen Gram comparison, literal
  zero-slice caller and full refined-rectangle containment are closed. The
  relative multiplier producer and same-object local finite-noise domination
  are closed. The old fixed-grid Borel layer now waits only for source-graph
  openness; the replacement chart has its own verified COV contract.
- The preceding 10,074 / 17,706 / 578–1,424–0–0 aggregate snapshot predates
  these registrations. A fresh aggregate replay is required before updating
  those counts.
- Scope: active second-stage N1/G2 only; all preceding-stage work is excluded.

## 2026-09-25 second-stage local finite-noise aggregate replay

- `lake build FlowAArchitectureProofs`: passed, **10,083 jobs**.
- Transitive trusted boundary: **17,832 VPSP declarations**; the new theorem
  boundaries use only `propext`, `Classical.choice`, and `Quot.sound`.
- Coverage: **587 cited / 1,433 closure / 0 missing / 0 uncovered** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260925_second_stage_n1_finite_noise_local.json`.
- Coverage SHA-256:
  `9e4658906daf49419e5a88dd740ca03d58ebda5af6c5b3409371688a70f4daa7`.
- Phase 00/01 archival SHA-256 remains
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- `jq empty todo.json` and `git diff --check`: passed before this entry.
- Scope: active second-stage N1/G2 only. Archived dependencies contribute zero
  to the current completion count.

## 2026-09-25 — focused general N1 gate correction

- `lake env lean Research/NoiseSelectedRectification/N1GeneralFixedSliceAreaKernelAudit20260925.lean`: exit `0`; axioms only `propext`, `Classical.choice`, `Quot.sound`.
- `lake env lean Research/NoiseSelectedRectification/P2NSRSFixedGridCOVValidityLayers20260925.lean`: exit `0`; all printed declarations use only the same three foundations.
- Both modules are registered in `FlowAArchitectureProofs` and `scripts/NSRTrustedBoundary.lean`.
- `lake env lean Research/NoiseSelectedRectification/N1GenericActualInverseGqDominationBoundary20260925.lean`: exit `0`; four printed theorems use only the standard three foundations.
- `lake env lean Research/NoiseSelectedRectification/N1GeneralFixedSliceCountableAreaComposition20260925.lean`: exit `0`; the countable composition theorem uses only the standard three foundations.
- `lake env lean Research/NoiseSelectedRectification/P2NSRSMovingCentreDeterminantLayers20260925.lean`: exit `0`; eleven printed layer/compact-exhaustion theorems use only the standard three foundations.
- `lake env lean Research/NoiseSelectedRectification/N1GeneralFixedSliceRefinedSubcellArea20260925.lean`: exit `0`; both subcell/assembly theorems use only the standard three foundations.
- `lake env lean Research/NoiseSelectedRectification/N1GenericActualZeroSliceGqCharge20260925.lean`: exit `0`; both principal-charge theorems use only the standard three foundations.
- `lake env lean Research/NoiseSelectedRectification/N1CertifiedRadiusAnchoredAllocation20260925.lean`: exit `0`; the radius-localization, compatible-allocation and common-rank assembly theorems use only the standard three foundations.
- `lake env lean Research/NoiseSelectedRectification/N1GenericFiniteNoiseNormalMultiplierGate20260925.lean`: exit `0`; both finite-noise factorwise theorems use only the standard three foundations.
- `lake env lean Research/NoiseSelectedRectification/P2NSRSMovingCentreSourceSliceLayers20260925.lean`: exit `0`; all ten printed source/slice and compact-exhaustion theorems use only the standard three foundations.
- Aggregate replay, trusted-boundary count, coverage snapshot, and hashes are refreshed after all parallel second-stage atoms land.
- QTDS, transferred JMAA, R4 and R7 are excluded from every current count.

Final second-stage general-N1 replay after all registered atoms:

- `lake build FlowAArchitectureProofs`: passed, **10,070 jobs**.
- `lake env lean scripts/NSRTrustedBoundary.lean`: passed, **17,633 VPSP declarations**, only `propext`, `Classical.choice`, `Quot.sound` permitted.
- Coverage: **574 cited / 1,420 closure / 0 missing / 0 uncovered** in `NSR_AUDIT_COVERAGE_SNAPSHOT_20260925_second_stage_general_n1_area_gq_final.json`.
- Coverage SHA-256: `3398748612b35060acbed44f75f68c34e45ca176599f46fbad8fc99160b04f38`.
- Phase 00/01 archival replay SHA-256: `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- `jq empty todo.json` and `git diff --check`: passed.
- Build replay includes archived modules for dependency coverage; those modules contribute zero to current second-stage completion.

## 2026-09-24 second-stage fixed-family actual-posterior replay

- Registered the epsilon-independent owned global COV family, the
  tangent-Gaussian-large compact safe-core head for the separate old
  parameterized union, and the genuine actual
  residual-posterior product factorization with uniform tangent tightness.
- Focused Lean checks passed; exported declarations have no `sorryAx`.
- `lake build FlowAArchitectureProofs`: passed, **10,053 jobs**.
- Transitive trusted boundary: **17,449 declarations**, standard three
  foundations only.
- Coverage: **565 / 1,403 / 0 / 0**, SHA-256
  `93640bae6abe9cffccc951d51f25d01b25427d406e95c0efae69fa7037adcc1d`.
- Archival Phase 00/01 hash:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.

## 2026-09-25 second-stage uniform owned-posterior convergence replay

- Registered the product-strip middleware, fixed-union restriction error
  convergence, exact fixed owned-source/numerator restriction identity,
  conditioned-posterior equality, sharp attained complement error, ambient
  eventwise convergence, and exact live-target pushforward.
- `lake build FlowAArchitectureProofs`: passed, **10,060 jobs**.
- Trusted boundary: **17,497 declarations**, standard three foundations only.
- Coverage: **565 / 1,410 / 0 / 0**, SHA-256
  `3243ad4cbe92995a0929803270604a86f2e966d06ce88c397c99a816b5ad7f9b`.
- Phase 00/01 archival hash:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- `git diff --check`: passed before this documentation append.
- Scope: second-stage N1/G2 only.
- `git diff --check`: passed before this documentation append.
- Scope: active second-stage N1/G2 only; QTDS, old JMAA, R4 and R7 are excluded.
- Literal interface note: the fixed uniform union and old parameterized union
  are not identified; at this snapshot the fixed-union compact-head bridge
  remained open and is closed by the next replay entry.

## 2026-09-24 second-stage fixed candidate-complement replay

- Registered direct Gaussian-full compact-head/thickness middleware for
  `affineUniformCandidateUnion` and genuine posterior complement decay at
  `epsilon → 0+`; no equality with the old parameterized union is assumed.
- `lake build FlowAArchitectureProofs`: passed, **10,054 jobs**.
- Trusted boundary: **17,462 declarations**, standard three foundations only.
- Coverage: **565 / 1,404 / 0 / 0**, SHA-256
  `1f530a834a0ac61762fe94cbfa9413379b8e1eaa9801edeb9a905939de9569ab`.
- Archival Phase 00/01 hash:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.

## 2026-09-24 second-stage uniform compact/tail replay

- Registered fixed refined tube geometry valid for every positive noise,
  compact-head finite-cover/thickening middleware, and genuine complete-
  posterior tangent-tail decomposition.
- `lake build FlowAArchitectureProofs`: passed, **10,050 jobs**.
- Trusted boundary: **17,363 declarations**, standard three foundations only.
- Coverage: **565 / 1,400 / 0 / 0** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_uniform_compact_tail.json`,
  SHA-256
  `6d6ed98a70ac8dfb1b732a96204db2a3bb69316e2e66802ac64bcff15dd5df81`.
- Phase 00/01 archival hash:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- Scope: active second-stage N1/G2 only; QTDS/JMAA is excluded.

## 2026-09-24 second-stage posterior candidate-error replay

- Registered the constant-one measurable-event error bound between the
  genuine posterior and candidate-restricted renormalization.
- `lake build FlowAArchitectureProofs`: passed, **10,047 jobs**.
- Trusted boundary: **17,292 declarations**, standard three foundations only.
- Coverage: **565 / 1,397 / 0 / 0** in
  `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_second_stage_posterior_candidate_error.json`,
  SHA-256
  `c68df79bd3d9c72f937c955326d581c619e678437a3a80dc6dafa4a71de75d71`.
- Phase 00/01 archival hash:
  `7dcf52e3cddecc640dd1cbd16f1e679be8584d9578a0dc5c923c01044c9c0566`.
- Scope: active second-stage N1/G2 only; QTDS/JMAA is excluded.

# Tao/PFR workflow alignment for NoiseSelectedRectification (2026-09-12)

This note records a workflow alignment, not a mathematical result.  It does
not promote any G0--G4 row, close a missing bridge, or turn a calibration into
the target theorem.

## Primary public sources checked

1. Terence Tao, [A slightly longer Lean 4 proof tour (5 Dec 2023)](https://terrytao.wordpress.com/2023/12/05/a-slightly-longer-lean-4-proof-tour/).
   The post explicitly describes writing a human-readable lower-case
   “blueprint” before Lean, refining it into a granular chain of inequalities,
   then filling the resulting atomic holes.  It also says that the holes may
   be filled in any order and parallelised, with Lean providing the objective
   kernel check.
2. Terence Tao, [Blueprint tag / PFR workflow posts](https://terrytao.wordpress.com/tag/blueprint/).
   The PFR description presents a dependency graph in which statement status,
   proof readiness, and completed proof are separate states; a downstream
   node can be locally formalised while an upstream node remains unfinished.
3. The project’s existing local references, which were checked against the
   public sources above: [`P2_N0_PROOF_MAP.md`](../P2_N0_PROOF_MAP.md),
   [`P2_N1_NONLINEAR_COAREA_BLUEPRINT.md`](../P2_N1_NONLINEAR_COAREA_BLUEPRINT.md),
   [`P2_INDEPENDENT_CLAIM.md`](../P2_INDEPENDENT_CLAIM.md), and
   [`BLUEPRINT.md`](../BLUEPRINT.md).  These already apply the same
   blueprint-first and dependency-DAG boundary to this project.

## Concrete protocol adopted here

The following are operational rules for this repository, extracted from those
sources and made project-specific.

| Rule | Required evidence in this project |
|---|---|
| Write the human statement and proof skeleton first | A named blueprint records hypotheses, conclusion, predecessor nodes, and a falsification/retirement condition before a new Lean declaration is promoted. |
| Atomise a conceptual bridge | Each node has one checkable obligation and one owner/file; a large analytic claim is not represented by a single opaque `sorry` or axiom. |
| Keep dependency states distinct | The ledger distinguishes `in_progress`, `blocked`, `failed`, `retired`, and `passed`; a compiled calibration or downstream statement never upgrades an unresolved predecessor. |
| Allow asynchronous parallel work | Independent blueprint atoms may be assigned to separate agents while the global G0→G5 order remains the promotion order. Each agent must return a file-level artifact and a command or theorem check. |
| Let the kernel decide local Lean claims | A theorem is counted as proved only after a fresh applicable `lake build`/target check and a trusted-boundary (`#print axioms` or equivalent) audit. Search suggestions, elaboration previews, and a running build are evidence of progress only. |
| Synchronise prose with code | When a local theorem is completed, update its blueprint/ledger state and dependencies; do not infer that the whole downstream theorem is complete. Tao’s PFR post explicitly notes that the human blueprint must be updated separately. |

## Mapping to the 00→05 plan

* **00 / G0 baseline.** Freeze the submitted theorem, source commit, build
  commands, environment, and claim ledger. A build in progress remains
  `in_progress`; only a finished reproducible command plus trusted-boundary
  evidence can pass G0-2.
* **01 / G1 literature audit.** Treat each comparator as an exact theorem
  statement with hypotheses and conclusion. Record what is actually checked,
  and keep priority/novelty questions separate from formal implication.
* **02 / G2 geometry.** Use a dependency DAG of atomic bridges (chart,
  Jacobian, area/coarea, allocation, tail). Existing witness-level Lean files
  may pass their local nodes, but the generic NSR-S bridge remains open until
  its own hypotheses are instantiated and checked.
* **03 / G3 posterior PDE.** Blueprint the curve, topology, weak derivative,
  source term, and limiting passage as separate nodes. A calibration criterion
  is not an identified PDE; missing uniform estimates must remain visible as
  blockers.
* **04 / G4 OU/rectification ODE.** Separate difference-quotient estimates,
  zero-refresh/graph limits, generator identification, dissipation, and
  stationarity. Endpoint or planar calculations can be completed in parallel,
  but cannot close the general nonlinear statement.
* **05 / execution ledger.** The ledger is the project’s dependency/status
  graph. Every row links to its evidence artifact and records the exact reason
  for `passed`, `in_progress`, `blocked`, `failed`, or `retired`; unresolved
  research questions are never labelled proved.

## Lean blueprint-first boundary

Before adding a declaration, the contributor should create or extend the
human blueprint with (i) the exact Lean-facing types and hypotheses, (ii) the
predecessor edge, (iii) the intended proof steps at atomic granularity, and
(iv) a counterexample or failure gate if a hypothesis is omitted.  During
implementation, independent atoms may be worked on concurrently.  Promotion
requires the local kernel check and trusted-boundary audit, then a ledger and
blueprint update.  This workflow permits useful progress while a long global
build runs, but it does not weaken the G0→G5 acceptance gates.

## Scope and non-claims

This alignment is process evidence only.  It supplies no coarea theorem,
posterior curve, weak PDE, OU limit, stationarity theorem, or novelty claim.
The statuses in [`05_execution_ledger.md`](05_execution_ledger.md) therefore
remain authoritative.


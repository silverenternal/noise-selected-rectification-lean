# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Repository summary

Lean 4 formalization workspace for the "noise selected rectification" research
program. The whole repo is the **formal-contract component** of a FlowA
system; the runtime model lives in `flowa-denovo-core` and is **not** in this
tree. A Lean proof here may establish an architectural invariant or expose a
missing assumption — it does **not** establish training convergence,
molecular validity, binding, ADMET, or clinical effect.

The currently active research target is a self-contained probability /
analysis / transport theorem about conditional barycentric fields under OU
regularization of a noninjective Gaussian transport. It is **not** an AI or
application manuscript.

## Build, lint, test

The project pins Lean **`v4.32.1`** in `lean-toolchain`. Install `elan` per
<https://lean-lang.org/install/>, then:

```bash
cd noise-selected-rectification-lean
lake build                                          # build everything declared in lakefile.lean
lake env lean Research/NoiseSelectedRectification/Foo.lean   # type-check one file
lake update                                         # only when deliberately upgrading deps; review lake-manifest.json diff
```

`lake build` validates the Lean declarations listed in `lakefile.lean`.
Markdown notes and manuscript drafts may describe open analytic bridges and
are **not** automatically certified by a build.

Do not commit `.lake/`, `.olean`, `.ilean`, or `.trace` files — see
`.gitignore`.

For interactive checking, open the repo root in VS Code with the Lean 4
extension; it detects `lean-toolchain` automatically.

## Trusted-boundary check (the main gate)

The repository enforces a hard **no-sorry / no-project-axiom** policy for
every `.lean` file under `Research/NoiseSelectedRectification/` via
`scripts/check_nsr_trusted_boundary.sh`. It:

1. Rejects any `axiom` / `opaque` / `sorry` in the research tree.
2. Rejects any research module not listed in
   `scripts/NSRTrustedBoundary.lean` (every NSR module must appear there as
   an explicit `import`, so the transitive axiom closure can be audited).
3. Runs `lake env lean` over every research file plus the trusted-boundary
   traversal, and parses the `#print axioms` output.
4. Only allows `propext`, `Classical.choice`, and `Quot.sound` in the
   reported axiom closure.

Run it from the repo root:

```bash
bash scripts/check_nsr_trusted_boundary.sh
```

This is the closest thing the repo has to "tests." Treat any failing exit
code as a hard error.

## High-level architecture

### Top-level layout

```
noise-selected-rectification-lean/
├── lakefile.lean, lake-manifest.json, lean-toolchain  # Lean 4.32.1 + Mathlib pin
├── FlowA/                                              # architecture-contract proofs (4 files)
├── FlowAArchitectureProofs.lean                        # library root
├── Research/
│   ├── NoiseSelectedRectification/    # the active pure-math research line (~900 files, ~700 .lean)
│   ├── CommutatorSafeChannelFreezing/ # exploratory / calibration branch
│   ├── FlowOEExpertAggregation/       # exploratory / calibration branch
│   └── StratifiedChemicalTransport/   # exploratory / calibration branch
├── scripts/
│   ├── NSRTrustedBoundary.lean        # audit loader
│   ├── check_nsr_trusted_boundary.sh  # the gate
│   └── NSRAuditCoverage.py            # coverage helper
├── todo.json                          # active proof-order and claim gate
├── todo/                              # numbered execution ledgers (00_…15_…)
├── certificates/, manuscripts/, output/  # rendered artefacts
```

The other three `Research/*` directories are exploratory / calibration
branches, **not** parallel submission claims. They may supply counterexamples
or techniques only after theorem-level prior-art review.

### Phase taxonomy inside `Research/NoiseSelectedRectification/`

Files are named with phase prefixes that correspond to the gate ordering
in `todo/` and `todo.json`:

- `P1*` — Phase I: profile-specific nonperiodic posterior-selection theorem
  (closed; the technical inventory lives in `P1_EXACT_THEOREM_TARGET.md`).
- `P2*` — **Phase II (active).** The genuinely derived nonproper countable
  mixed-codimension theorem. Roadmap: `P2_PHASE_II_ROADMAP.md`. Active
  charter: `P2_INDEPENDENT_CLAIM.md`. F-side class fixed in
  `P2_G0_EXACT_CLASS.md`. Near-level escape gate checked in
  `P2NearLevelGapCounterexample.lean`.
- `P3*` — Phase III (later).
- `R*` — bridge / reduction work (e.g. `R1*` fixed prior, `R2*` log-tail,
  `R4*` coalescing contact, `R5*` clean Gaussian, `R7*` critical phase).

### `VPSP` namespace convention

Inside the research files, the proof namespace is `VPSP.*` (e.g.
`VPSP.R2BetaLogTailLeanAtoms.integrable_iff_kappa_negative`). The
trusted-boundary file lists every module that must remain loaded and every
declaration that must remain exported. Adding a new `.lean` file in the
research tree requires a paired `import` in
`scripts/NSRTrustedBoundary.lean`, otherwise `check_nsr_trusted_boundary.sh`
will fail.

### The gate order and Tao/PFR-style workflow

The repository follows the proof workflow documented in
`Research/NoiseSelectedRectification/MEMORY.md` and
`todo/TAO_WORKFLOW_ALIGNMENT_20260912.md`:

1. Write a finite human-readable blueprint before promoting a theorem.
2. Split a conceptual bridge into independently checkable proof or source
   atoms with explicit predecessors and retirement tests.
3. Keep `in_progress`, `blocked`, `failed`, `retired`, and `passed` distinct.
4. Parallelize independent atoms, but promote only in the global `00→05` gate
   order and only after an independent audit.
5. Treat Lean builds and trusted-boundary checks as evidence only for the
   exact local declaration they cover.
6. Synchronize the blueprint, manuscript, audit record, and execution ledger
   whenever an atom changes state.

**Do not** infer general theorems, priority, novelty, journal quartile, or
submission readiness from a local calculation, finite source comparison, or
successful build. `todo.json` and `todo/` remain authoritative.

### Three independent gates (per `ASSUMPTION_TRUST_AUDIT.md`)

1. **Transitive proof trust** — enforced by the trusted-boundary script.
2. **Non-circular hypotheses** — every promoted claim must have a witness
   whose assumptions are independently instantiated on the intended object.
   Forbidden in a main theorem: assuming the convergence / contraction /
   stationarity / uniqueness you are about to conclude; an inconsistent
   admissible class; replacing a rectification derivative by a candidate
   multiplier as a hypothesis and then claiming the multiplier was derived;
   inferring pointwise flow completeness from weighted divergence alone.
3. **Theorem-level prior-art novelty** — see `P1_PRIOR_ART_COMPARATOR_MATRIX.md`
   and `P2_N0_COMPARATOR_MATRIX.md`. Promotion requires that M1–M4 yield a
   theorem surviving the prior-art gate as nonstandard.

### Claim / journal policy

- The first paper may be promoted only if M1–M4 yield a theorem that
  survives the prior-art gate as nonstandard.
- Generator, dissipation, polar selection, and annealing belong to a later
  paper and require M6 plus a fresh operator-level comparison.
- Journal choice is deferred until the theorem is fixed; no quartile is
  stored as a project fact.
- Publication-facing material must use standalone mathematical definitions
  and must remain valid after removing all project, AI, and empirical
  terminology.

## Where to look first

| Need | File |
|---|---|
| Build a single file | `lake env lean Research/NoiseSelectedRectification/Foo.lean` |
| Run the trust gate | `bash scripts/check_nsr_trusted_boundary.sh` |
| Current claim gate | `todo.json` + `todo/00_05_CURRENT_GATE_RECONCILIATION_*.md` |
| Phase-II target | `Research/NoiseSelectedRectification/P2_PHASE_II_ROADMAP.md` |
| Phase-II charter | `Research/NoiseSelectedRectification/P2_INDEPENDENT_CLAIM.md` |
| F-side class | `Research/NoiseSelectedRectification/P2_G0_EXACT_CLASS.md` |
| Trust policy | `Research/NoiseSelectedRectification/ASSUMPTION_TRUST_AUDIT.md` |
| Workflow rules | `Research/NoiseSelectedRectification/MEMORY.md`, `todo/TAO_WORKFLOW_ALIGNMENT_20260912.md` |
| Adding a new module | Edit both the file and `scripts/NSRTrustedBoundary.lean` |
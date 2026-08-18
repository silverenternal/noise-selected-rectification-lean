# Lean 4 formalizations for Noise Selected Rectification

This private repository contains Lean 4 proof artifacts, proof-boundary notes,
and manuscript sources for the associated analysis research.  It is an
independent Lean workspace; it does not contain the parent de-novo model.

## Install and build / 安装与构建

The project pins Lean **v4.32.1** in `lean-toolchain`.  Install the Lean toolchain
manager (`elan`) using the [official setup guide](https://lean-lang.org/install/),
then clone this repository and build it:

```bash
git clone git@github.com:silverenternal/noise-selected-rectification-lean.git
cd noise-selected-rectification-lean

lake build
```

`lake build` automatically downloads the Mathlib revision locked in
`lake-manifest.json` when required.  The first build may take several minutes.
Use an HTTPS clone URL instead if preferred; the repository is private.

## Lake usage / Lake 用法

```bash
# Check a single proof file with this project's Lean and dependencies.
lake env lean Research/NoiseSelectedRectification/FiniteStratifiedGaussianPosteriorSelection.lean

# Rebuild all declared library roots after cross-file changes.
lake build

# Only when deliberately upgrading dependencies; review the resulting lock-file change.
lake update
git diff -- lake-manifest.json
```

Do not commit `.lake/`, `.olean`, or `.ilean` files.  They are reproducible
local dependency/build products.  For interactive checking, open the repository
root in VS Code with the official Lean 4 extension; it detects `lean-toolchain`.

## Layout / 目录

- `Research/NoiseSelectedRectification/` — active pure-analysis development,
  theorem boundaries, Lean proofs, and manuscript sources.
- `Research/CommutatorSafeChannelFreezing/`,
  `Research/FlowOEExpertAggregation/`, and
  `Research/StratifiedChemicalTransport/` — separate formal research lines.
- `FlowA/` and `FlowAArchitectureProofs.lean` — architecture-contract proofs.
- `todo.json` — active proof-order and claim gate; read it before extending a
  theorem or promoting a result.

The active second-stage target and its strict non-conclusions are in
[`Research/NoiseSelectedRectification/P2_PHASE_II_ROADMAP.md`](Research/NoiseSelectedRectification/P2_PHASE_II_ROADMAP.md).
Its standalone F-side class is fixed in
[`P2_G0_EXACT_CLASS.md`](Research/NoiseSelectedRectification/P2_G0_EXACT_CLASS.md);
the near-level escape gate is checked in
[`P2NearLevelGapCounterexample.lean`](Research/NoiseSelectedRectification/P2NearLevelGapCounterexample.lean).

## Formal boundary / 形式化边界

`lake build` verifies the Lean declarations listed in `lakefile.lean`.  The
formal claim boundary is the theorem statements and their imports; Markdown
notes and manuscript drafts may describe open analytic bridges and are not
automatically certified by a build.

## FlowA component boundary

This repository is the formal-contract component of the FlowA system. The
runtime model is governed by `flowa-denovo-core`; this project owns theorem
statements, assumptions, counterexamples, and proof artifacts only. A Lean
proof may establish an architectural invariant or expose a missing assumption,
but it does not establish training convergence, molecular validity, binding,
ADMET, or clinical effect.

When a proof relies on an implementation-facing contract, pin the corresponding
FlowA source and evidence provenance in the proof notes. Changes to model state,
Flow-oE routing, or re-inference semantics require reviewing the relevant Lean
assumptions before any claim is promoted.

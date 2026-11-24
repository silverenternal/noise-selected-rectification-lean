# N1 final independent-atom scan (2026-09-26)

## Scope

This scan compares the active N1 gate, its `remaining`/`next_formal_substep`, the three structured blocked interfaces, all N1 Lean sources dated 2026-09-26, and the registered N1 evidence list.  The scan excludes archived N4/N5/QTDS material and does not treat affine callers as generic NSR-S results.

## Result

No additional independent non-physical N1 theorem was found that can be closed without consuming an already blocked interface.  The pure-dimensional allocation chain already exports both the epsilon-dependent finite-head theorem and its epsilon-uniform and bounded-weight variants:

- `N1PureDimensionalFiniteHeadTail20260925.exists_finset_certifiedFiniteNoiseMass_tail_lt`;
- `N1PureDimensionalFiniteHeadTail20260925.exists_finset_uniform_certifiedFiniteNoiseMass_tail_lt`;
- `N1PureDimensionalWeightedFiniteHead20260926.exists_finset_uniform_bounded_weighted_certifiedFiniteNoiseMass_tail_lt`.

The current N1 `next_formal_substep` asks for compact-head cell limits, a common intrinsic `G_q` tail, and numerator reassembly.  Those are consumers of N2/N3 physical cell/image transport and the common-majorant interfaces; restating them as N1-only would duplicate existing theorems or overclaim a generic physical result.

The only remaining N1 interfaces are therefore:

1. `N1_SAFE_CORE_ATLAS_TARGET`: exact whole-zero-fibre cover is obstructed by boundary remainder;
2. `N1_RELATIVE_BALL_ZERO_FIBRE_COV`: relative-ball control gives only cell ∩ zero-fibre and cannot supply intrinsic Hausdorff/coarea transport;
3. `N1_GENERIC_PHYSICAL_COAREA`: generic nonlinear Hausdorff/coarea identification is absent.

Each is already recorded as structured `blocked` with evidence and next action in `todo.json`.  No source was promoted, and no N1 parent gate was changed by this scan.

## Verification

The scan was followed by focused checks of the three finite-head modules and the project audit.  Expected checks are:

```text
lake env lean Research/NoiseSelectedRectification/N1PureDimensionalFiniteHeadTail20260925.lean
lake env lean Research/NoiseSelectedRectification/N1PureDimensionalWeightedFiniteHead20260926.lean
jq empty todo.json
```

The corresponding declarations use only the project trusted boundary; they introduce no `sorryAx` or user axiom.

## Independent recheck

An independent filename/theorem scan on the final worktree found 22 N1 sources
dated `20260926` (the boundary/core, affine intrinsic, rank, and weighted-head
atoms). Every one is referenced either by `todo.json` or by an N1 evidence
record; no unregistered N1 source was found.  The three potentially reusable
rank/head candidates were replayed from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1RankTransportNecessityCountermodel20260926.lean
lake env lean Research/NoiseSelectedRectification/N1CommonRankKernelDimensionBridge20260926.lean
lake env lean Research/NoiseSelectedRectification/N1PureDimensionalWeightedFiniteHead20260926.lean
```

All three commands exit successfully.  Their declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`; the displayed messages are
Lean linter/deprecation warnings and not proof failures.  The scan therefore
does not promote any additional N1 theorem or alter the three blocked
interfaces above.

## Later scope correction and F-side closure

The earlier phrase "generic nonlinear coarea/Hausdorff transport absent"
was too broad. `N2SelectedCellGlobalZeroNormalArea20260926` and
`N2SelectedZeroSectionWeightedGqBudget20260926` already prove the generic
nonlinear **zero-normal selected-section** Hausdorff area and weighted
pushforward for the actual allocation. The registered
`N1N2FsideDerivativeWeightedZeroSectionTail20260926` now composes them with
a uniform bound on the *actual F-side derivative* to remove an abstract
normal-Gram premise and obtain a same-allocation finite weighted zero-section
tail. Evidence:
`N1_N2_FSIDE_DERIVATIVE_WEIGHTED_ZERO_SECTION_TAIL_EVIDENCE_20260926.md`.

The subsequent `N2GaussianTangentTranslationEnvelope20260926` proves a
**per-cell** off-fibre finite-noise inverse-COV Gaussian envelope and rank
power bound on the entire actual selected image. The remaining N1/N2
interface is now the **countable same-allocation physical budget** for its
centre/determinant coefficients, or a different bridge to the intrinsic
owner `G_q` charge. The structured blocker in `todo.json` has been updated;
N1 remains `in_progress`.

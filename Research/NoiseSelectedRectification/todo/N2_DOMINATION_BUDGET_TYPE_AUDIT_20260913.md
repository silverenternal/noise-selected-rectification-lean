# N2 domination-to-budget type audit

`P2NSRSGaussianCellDomination.lintegral_gaussianWeighted_residual_le_weight`
returns, for one set `cell`, an ENNReal inequality between two lintegrals. Its
left side can define a noise-indexed mass, but `P2UniformCellIntegralBudget.Spec`
requires a separate noise-independent `budget : ι → ℝ≥0∞` and the field
`mass_le_budget` for every cell and admissible noise.

The domination theorem supplies no cell index, no finite tsum of Gaussian-cell
weights, and no comparison of that weight integral with
`closedGridIntrinsicGqStratumMass`. Thus it cannot instantiate `Spec` without
adding exactly the missing N2 geometric budget assumption. No ENNReal bridge
was added; N2 remains `in_progress`.

## Reproducible check and next action

The supporting atom is checked locally with:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSGaussianCellDomination.lean
```

This command has no network or external-data dependency and exits successfully;
its declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.
Consequently there is no environment blocker to clear.  The next mathematical
action is to supply (from NSR-S geometry) a cell index and a finite,
noise-independent bound on the Gaussian-weighted cell integrals.  If that input
cannot be derived, retain this audit and the existing repeated-owner
counterexample as the blocker rather than introducing a fallback assumption.

## Call-site audit (2026-09-13)

Repository search finds no downstream invocation of
`exists_finset_uniform_tail_lt` or `normalized_cell_tail_le_budget_tail` beyond
their defining module. This is expected: no current NSR-S declaration constructs
the required indexed `Spec`; in particular, `promotedPhysicalTubeAllocation`
has cells but no proved finite, noise-independent budget indexed by those cells.
The API is therefore verified but presently uninstantiated for N2.

## Periodic explicit-complement cell-index audit (2026-09-13)

`P2NSRSPeriodicExplicitNonescape` defines one measurable explicit physical
region and proves a bound on its entire complement. It contains no `Finset`,
stratum/cell index, disjoint cell family, or finite-head decomposition. Hence
its `ε⁻¹`-scaled complement limit cannot furnish the finite-subfamily premise
needed by the uniform-tail API. A new decomposition would require additional
geometric ownership and budget estimates, which are precisely the unresolved
N2 bridge.

## Environment/call verification (2026-09-13)

From the Lake root, both commands succeed:

```text
lake env lean Research/NoiseSelectedRectification/P2UniformCellIntegralBudget.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSGaussianCellDomination.lean
```

The first checks the finite-head and budget-tail declarations; the second checks
Gaussian cell domination. Their printed axiom sets are exactly
`propext`, `Classical.choice`, and `Quot.sound`. The second command emits only
unused-argument linter warnings; there are no errors or `sorryAx`. The missing
fields remain semantic (cell indexing and noise-independent intrinsic budget),
not environment or import failures.

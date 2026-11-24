# N1 pure-dimensional finite head/tail evidence (2026-09-25)

## Kernel-checked result

`N1PureDimensionalFiniteHeadTail20260925.lean` proves
`exists_finset_certifiedFiniteNoiseMass_tail_lt`.

Given the existing explicit interfaces

- `HasCleanStratumCompatibility`, `HasLocalStratumOwnership`,
- `GaussianPriorCompatibility`, `HasZeroFibreStratumDimensions`,
- a finite `HasClosedGridIntrinsicGqBudget`, and
- `0 < epsilon`,

it constructs the same certified radius anchored allocation used by the
pure-dimensional finite-noise estimate and, for every `eta > 0`, a finite
`head : Finset ℕ` such that

```text
∑' i : {i // i ∉ head},
  certifiedFiniteNoiseMass ... epsilon i < eta.
```

The proof first applies the rank-factor global budget.  The finite rank sum
is finite by `pureDimensionalRankFactor_ne_top`; the intrinsic `G_q` sum is
finite by `HasClosedGridIntrinsicGqBudget`.  Therefore the total cell mass is
not `∞`, and `ENNReal.tendsto_tsum_compl_atTop_zero` gives the finite head.

## Scope boundary

This is a genuine countable cell-sequence tail estimate.  It does not identify
the finite head with a compact physical region, prove a small-noise limit on
an arbitrary disjointified cell, or provide the common `G_q` tail domination
needed for posterior numerator reassembly.  Those remain explicit N2/N3
interfaces.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N1PureDimensionalFiniteHeadTail20260925.lean
```

passes.  The declaration has no `sorryAx`; its printed axioms are only
`propext`, `Classical.choice`, and `Quot.sound`.

## Uniform-in-noise refinement

The same module also proves `exists_finset_uniform_certifiedFiniteNoiseMass_tail_lt`.
It defines the epsilon-independent rank-factor majorant

```text
M i = pureDimensionalRankFactor prior (normalRank (center i))
      * allocatedPrincipalCharge i
```

and charges its tsum to the same finite rank sum times the one intrinsic
`G_q` budget.  Consequently one finite `head` works simultaneously for every
`epsilon > 0`, with the certified finite-noise tail on its complement below
`eta`.  This is a genuine uniform sequence-level `N`-then-noise interface;
it still does not supply local rescaled cell limits or identify a compact
physical head.

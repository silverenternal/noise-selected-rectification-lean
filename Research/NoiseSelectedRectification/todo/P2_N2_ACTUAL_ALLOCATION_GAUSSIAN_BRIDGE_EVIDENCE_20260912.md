# N2 actual allocation Gaussian bridge: verification evidence (2026-09-12)

## Scope

This note records a kernel check of the one-cell prior-compatibility node. It
does not assert the missing nonlinear area/coarea estimate or any global
`G_q` tail bound.

## Command

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSActualAllocationGaussianBridge.lean \
  -o /tmp/P2NSRSActualAllocationGaussianBridge.olean
```

Exit status: `0`.

## Checked declarations

The source emits `#print axioms` for all four declarations:

1. `promotedAllocatedCell_residualGaussianLikelihood_eq_gaussianWeighted_volume`;
2. `promotedAllocatedCell_test_mul_residualGaussianLikelihood_eq_gaussianWeighted_volume`;
3. `gaussianBridge_cell_eq_promotedAllocatedCell`;
4. `standardGaussian_promotedAllocatedCell_residualGaussianLikelihood_eq_gaussianWeighted_volume`.

Each declaration has exactly the ambient Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

## Mathematical content certified

The first two declarations convert evidence and bounded-test numerator
integrals on the *same* promoted physical allocation cell to Gaussian-weighted
ambient-volume integrals. The third declaration identifies that cell with the
canonical near-level allocation cell. The fourth instantiates the conversion
with the standard Gaussian probability prior.

These are finite-noise measure identities. They do not supply a uniform
cellwise distortion estimate, a fixed-slice area/coarea theorem, or a sum over
strata. Consequently N2 remains `in_progress` until the right-hand side is
bounded by the single intrinsic `closedGridIntrinsicGqStratumMass` field.

## 2026-09-13 bridge audit: exact remaining edge

For a cell `C_{ε,n}`, the missing statement is an **integral** estimate of the
form

```text
∫ x in C_{ε,n},
    (standardGaussianNormalizingConstant d * gaussianWeight x)
      * residualGaussianLikelihood data ε x ∂volume
  ≤ K * (ε ^ q) * closedGridIntrinsicGqStratumMass q data ... n
```

where `K` is independent of `ε` and `n` on the admissible noise window (or
the corresponding rescaled-normal version).  Measurability and the pointwise
bound `residualGaussianLikelihood ≤ 1` give only domination by Gaussian
weight; they do not relate weighted physical-cell volume to intrinsic `G_q`
mass.  `P2UniformCellIntegralBudget` can consume such an estimate, but its
`mass_le_budget` field is precisely this missing edge.  The area atoms prove
local chart identities and cannot supply the global normal-tube/cell-to-`G_q`
estimate.  No sound Lean theorem was promoted in this pass; N2 remains
`in_progress` with this minimal blocker explicit.

## Periodic supporting atom (2026-09-13)

The existing `P2NSRSPeriodicExplicitNonescape` module supplies a concrete
finite-noise set-integral estimate on the periodic explicit complement and
proves
`rescaled_setIntegral_periodicNSRS_explicitComplement_tendsto_zero`: for every
probability measure and every `q`, the complement residual integral divided by
`ε^q` tends to zero as `ε → 0+`.  This is genuine `ε^q`-scaled integral control
for one witness, but its region is the explicit complement rather than an
arbitrary allocated cell, so it does not instantiate `mass_le_budget` for N2.

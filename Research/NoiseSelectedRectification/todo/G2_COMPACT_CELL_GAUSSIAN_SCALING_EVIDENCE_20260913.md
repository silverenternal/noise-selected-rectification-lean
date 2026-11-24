# Local actual physical-cell rank-power estimate

Blueprint: `todo/G2_COMPACT_CELL_GAUSSIAN_SCALING_BLUEPRINT_20260913.md`.
Source: `P2CompactCellGaussianScaling.lean`.
Log: `todo/G2_COMPACT_CELL_GAUSSIAN_SCALING_CHECK_20260913.log`.

## Verified result

`exists_positiveRadius_actualCellMass_le_noise_pow_rank` proves:

Given a clean NSR-S skeleton, local stratum ownership, a Gaussian-compatible
prior, and x in a literal stratum, there exist r>0 and K≥0 such that for all
epsilon>0,

```text
integral_(Xi(closedBall(Phi(x),r))) L_epsilon(z) dmu(z)
  ≤ K epsilon^(rank DF(x)).
```

The physical region is the image of the actual inverse coordinate map. Its
positive-radius compact cell, chart-target containment, inverse agreement
and C1 certificates are derived from the existing owned-cell theorem.
The raw target-to-ambient linear equivalence is constructed internally;
neither a chart, a derivative bound, a cell-mass budget, nor a limiting law
is supplied as an additional premise.

## Complete proof chain

The new module proves five theorems:

1. `integral_shiftedGaussian_eq_noise_pow`: exact Gaussian integral scaling
   under normal translation and positive scalar rescaling in arbitrary
   finite-dimensional real inner-product spaces.
2. `integrable_shiftedGaussian`: finite normal Gaussian mass, obtained from
   the project's verified integrability theorem.
3. `exists_compactCell_projectedGaussian_bound`: push volume through the
   actual fixed linear equivalence e, derive its additive Haar scalar,
   dominate the compact image by the cylinder over its compact tangent
   projection, and use product integration. This gives `K epsilon^rank`.
4. `exists_actualPhysicalCellMass_le_noise_pow_rank`: combine this full
   Haar/Fubini/scaling calculation with the previous module's *actual*
   Gaussian-prior COV and its derived uniform Jacobian/prior bound.
5. `exists_positiveRadius_actualCellMass_le_noise_pow_rank`: discharge the
   cell premises through F-side owned-cell extraction.

In particular, the last Haar/Fubini/scaling chain recorded as an unformalized
mathematical derivation in
`todo/G2_INVERSE_CELL_PROJECTED_GAUSSIAN_EVIDENCE_20260913.md` is now kernel
checked in this module. That older file remains a historical checkpoint.

## Exact scope

The constant K is uniform in positive epsilon for this one derived compact
cell. It can depend on x, the cell, the chart and the Gaussian prior. The
exponent is the literal derivative rank, definitionally `data.normalRank x`.
No identification with an independently declared stratum codimension is
assumed or claimed.

This is local upper-mass control, not a global summable intrinsic G_q budget.
It does not prove a noise-independent family of bounds comparable to
intrinsic slice mass, countable allocation tail decay, a lower evidence
asymptotic, or the general posterior limit. These remain the required next
research steps; G2-2 must not be promoted solely from this theorem.

## Validation

From repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2CompactCellGaussianScaling.lean
```

Focused check exits 0 with no warnings. All five printed theorem boundaries
are exactly `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or
user axioms occur. A compiled olean was also emitted at the normal Lake
module path for subsequent imports.

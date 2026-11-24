# Higher-rank actual cell vanishing evidence

Source: `P2LocalHigherRankCellVanishing.lean`.
Blueprint: `todo/G2_LOCAL_HIGHER_RANK_VANISHING_BLUEPRINT_20260913.md`.
Log: `todo/G2_LOCAL_HIGHER_RANK_VANISHING_CHECK_20260913.log`.

`exists_positiveRadius_rescaledCellMass_tendsto_zero` proves that if
`q < data.normalRank x`, there exists r>0 such that the literal physical
inverse-cell likelihood mass divided by epsilon^q tends to zero along
`nhdsWithin 0 (Ioi 0)`.

The theorem takes only clean compatibility, local stratum ownership,
Gaussian-prior compatibility, actual stratum membership and the strict rank
inequality. It extracts the compact cell and uniform mass constant from
`P2CompactCellGaussianScaling.exists_positiveRadius_actualCellMass_le_noise_pow_rank`.
It then proves the nonnegative squeeze against `K epsilon^(rank-q)` and its
zero limit. No cell budget, chart or evidence lower bound is assumed.

The mass is unnormalized likelihood mass. This theorem does not itself
show normalized posterior suppression or countable higher-rank mass decay;
those require, respectively, the lower-rank evidence floor and a uniform
summable allocation budget.

Focused Lean check from repository root succeeds with exit code 0 and no
warnings. The theorem's printed axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`. No `sorryAx` or user axioms occur.

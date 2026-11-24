# Actual normalized high-rank finite-head suppression

`P2NSRSFiniteHeadPosteriorSuppression.lean` proves:

- `tendsto_head_mass_div_fullEvidence_zero`: for a fixed finite head of the
  original canonical physical allocation, if every chosen canonical base
  rank exceeds `data.normalRank x0` at an actual stratum point x0, the actual
  head likelihood integral divided by the actual full ambient evidence
  tends to zero through positive noise.
- `residualPosteriorMeasure_toReal_apply`: on any measurable S at positive
  noise, the real mass of the existing `residualPosteriorMeasure` equals
  the actual likelihood integral over S divided by full evidence. The
  proof uses its actual withDensity definition, established integrability
  and nonnegativity of the normalized weight, and the exact energy/residual
  likelihood identity.
- `tendsto_residualPosteriorMeasure_head_toReal_zero`: the first limit holds
  directly for the real mass that this genuine posterior measure assigns
  to the same physical head union.

The posterior result assumes Gaussian prior compatibility and a probability
prior, plus the existing clean-stratum compatibility, ownership, near-level
nonescape, and nonempty-fibre inputs used to define the canonical allocation.
No numerator limit, evidence floor, cell budget, or posterior equality is
assumed. The proof obtains the floor from
`P2NSRSLocalEvidenceLower.exists_fullEvidence_ge_noise_pow_rank`, and the
numerator limit from `P2NSRSFiniteHeadRankSuppression`. It squeezes the ratio
by `(headMass / epsilon^rank(x0)) / c` on the derived positive-noise window.

Focused command after root confirmed its successful dependency build:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteHeadPosteriorSuppression.lean \
  -o /tmp/P2NSRSFiniteHeadPosteriorSuppression.olean
```

Exit 0. The log
`todo/G2_3_ACTUAL_FINITE_HEAD_POSTERIOR_SUPPRESSION_CHECK_20260913.log` prints
only `propext`, `Classical.choice`, `Quot.sound` for all three declarations.
The root-owned evidence-floor module was imported after confirmation that
its current source had been compiled successfully; it was not rebuilt or
edited by this task.

This is a genuine normalized posterior conclusion for each fixed finite
head. It does not assume or prove that x0 minimizes rank globally. A derived
minimum-rank witness can instantiate x0, but the argument still does not
control the infinite union of higher-rank cells, because the head is fixed
before epsilon tends to zero. Infinite tail control, intrinsic G_q charge
domination, and the full weak posterior limit remain open. No G2/G3 global
gate is promoted on this finite-head result alone.

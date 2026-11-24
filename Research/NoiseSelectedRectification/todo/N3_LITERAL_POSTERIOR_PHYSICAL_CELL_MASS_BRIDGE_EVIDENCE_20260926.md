# N3 literal posterior to physical cell mass (2026-09-26)

`P2N3LiteralPosteriorPhysicalCellMassBridge20260926.lean` contains two
kernel-checked declarations.

`literalPosterior_cell_mass_le_physical_image_integral` uses the actual
`residualPosteriorMeasure`, the literal promoted allocation cell, the actual
`residualGaussianLikelihood`, and the full evidence integral. If

```text
Z_epsilon ≥ c epsilon^rank,
∫_cell likelihood_epsilon dμ
  ≤ c epsilon^rank * (∫_physical-image q_epsilon dν).toReal,
```

and the physical integral is finite, then the posterior mass of that literal
cell is at most the physical integral. The proof uses the exact
`residualPosteriorMeasure_toReal_apply` identity and positivity of the actual
evidence; no abstract law is substituted. This discharges the *normalization*
step in the `hcell` premise of
`literalPosterior_head_complement_le_physical_tail_add_cemetery`.

`literalPosterior_dirac_promoted_cell_mass_one` proves that for a Dirac prior
at any point of a promoted cell, the genuine finite-noise posterior gives
that cell mass one. The current promoted-cell geometry permits off-zero-fibre
points, so an estimate confined to the zero slice cannot control the literal
cell mass for all probability priors. This atomic test does not refute a
theorem restricted to Gaussian-compatible priors; such a theorem still needs
an off-fibre normal-coordinate transport argument.

The earliest open typed boundary is now the **raw same-cell comparison**:
derive the displayed inequality from the actual inverse normal chart,
literal promoted cell/image identity, Jacobian and Gaussian likelihood,
with one epsilon-uniform `G_q` majorant. The F-derived local zero-slice
Hausdorff bound proves none of this off-fibre comparison. The existing
minimum-rank evidence floor can supply the first displayed premise on an
eventual positive-noise window, but does not supply the second.

Reproduction from repository root:

```sh
lake env lean Research/NoiseSelectedRectification/P2N3LiteralPosteriorPhysicalCellMassBridge20260926.lean
```

Both declarations report only `propext`, `Classical.choice`, `Quot.sound`.

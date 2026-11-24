# Same-allocation selected-cell sublevel charge assembly

`N2SelectedCellSublevelChargeAssembly20260926.lean` closes the countable
**assembly** step for a physical sublevel certificate. If each measurable
selected cell obeys, for `0<t≤delta/2`,

```text
mu(cell_n ∩ {rho≤t}) ≤ charge_n · ofReal(t^q),
```

and `∑ charge_n < ∞`, the initial-index physical tail satisfies

```text
mu.real(tail_N ∩ {rho≤t}) ≤ C_N t^q,
C_N = (∑_{k≥0} charge_{k+N}).toReal → 0.
```

The proof uses countable subadditivity on **that same tail**, summability of
the charge, and the previously checked restricted-sublevel Gaussian shell
bound. It then gives an eventual `epsilon^{-q}` likelihood tail. The final
theorem specializes `cell_n` to the *literal canonical NSR-S selected cells*,
`rho(z)=‖data.residual z‖`, and the integrand to the genuine
`residualGaussianLikelihood`. The existing `hnonescape` premise remains
explicit; measurable cells and residual measurability are derived internally.

Focused replay from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2SelectedCellSublevelChargeAssembly20260926.lean
```

All printed axioms are standard (`propext`, `Classical.choice`, `Quot.sound`).
This theorem **does not derive** the local physical charge inequality or
the charge sum from the intrinsic F-side `G_q` budget. Supplying arbitrary
summable charges would merely restate an atlas-majorant assumption. Generic
N2 therefore remains open; the precise geometric next step is a physical
coarea/owner-charge estimate for each actual cell with a charge provably
summable from the existing owner `G_q` integral.

Subsequent progress: `N2SelectedCellSublevelFromGaussianEnvelope20260926`
now derives the local inequality for one **explicit** Gaussian-envelope
coefficient on every actual selected cell. Its countable summability from
the owner `G_q` integral remains open; see
`N2_SELECTED_CELL_SUBLEVEL_FROM_GAUSSIAN_ENVELOPE_EVIDENCE_20260926.md`.

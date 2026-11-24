# Original canonical selected-cell Gq determinant interface

**Correction (2026-09-27): the displayed determinant equality below is retired as stated.**
`P2NSRSOwnedLocalCOVCell.abs_det_fderiv_canonical_localCOVCellChart_base`
proves that the actual canonical chart has absolute determinant exactly `1`
at its selected base point. For a sheet base `(s₀,0)`, the proposed right-hand
side below equals `D(s₀,s₀,0)/sqrt(G₀(s₀)) = sqrt(G₀(s₀))`, which is generally
greater than `1`. Hence it cannot hold for the original canonical chart,
even before the all-cell safe-window problem is addressed. The scalar
projected-coordinate chart and the derivative-normalized canonical chart
have different base scales. A valid replacement must explicitly compose the
coordinate transition and its determinant. That corrected same-chart formula
is now proved in `N2PeriodicCanonicalChartDetGerm20260927.lean` under the
precise conditions below. No existing physical-root-box theorem uses this
retired equality.
For the concrete sheet centre `s₀=1/2`, `G₀=2`, so the asserted right-hand
side is `sqrt(2)` while the proved canonical left-hand side is `1`.

The actual selected-cell inverse COV is already proved: its integrand contains `selectedCellInverseJacobian`, defined as the reciprocal absolute determinant of the original `localCOVCellDerivative` at the selected physical inverse. The scalar periodic calculation gives `D(s₀,s,h)=1+sin(πs₀)sin(πs)−2h` and `G₀(s₀)=1+sin²(πs₀)`, with `D>0` on a safe sheet-centred window. The scalar cancellation gives `sqrt(G₀)/D` in its **projected Euclidean normal/tangent coordinates**, not in the derivative-normalized original canonical square chart.

**Retired proposed equality**, previously thought to be the minimal missing
bridge on the same original selected cell: for every `w` in its chart image,
with `z=selectedCellPhysicalInverse ... w`, show

`|(localCOVCellDerivative ... z).det| = D(s₀, (planeToPair z).1, (planeToPair z).2) / sqrt(G₀(s₀))`.

The canonical chart's first coordinate is the derivative-range projection of the nonlinear residual, and its tangent coordinate is the frozen derivative kernel coordinate. Its ambientization is the inverse of the product-coordinate derivative at the base. The **corrected formula is now proved**: `periodicCanonicalChart_det_at_sheet_germ` gives the signed actual canonical determinant `D/G₀` for every evaluation point at a fixed periodic sheet base. More strongly, the original least-grid COV certificate already has `|det(z)-1|<1` throughout its source. Thus `canonical_grid_signed_det_pos` and `periodic_originalSelectedSheetCell_frozenD_pos` give `D>0` on the **entire original allocated cell** whenever its centre lies on the sheet; `periodicOriginalSelectedJacobian_eq_G_div_D_of_sheet_centre` then gives inverse Jacobian `G₀/D` throughout that cell's selected chart image. No radius or `k≥15` premise remains for this sheet-centred all-cell identity. See `todo/N2_PERIODIC_CANONICAL_CHART_DET_GERM_BLUEPRINT_20260927.md`. The separate issue is identifying and controlling all relevant cell centres and summing their physical charges; the generic `G_q` bridge is not closed by a pointwise determinant formula.

`periodicOriginalSelectedJacobian_eq_corrected_iff_forwardDet` proves, on the same original selected inverse and under the safe-window premises, that the corrected inverse formula is **equivalent** to the precise forward determinant equality `|det|=D/G₀`. This isolates a single honest missing chart computation; it does not supply the missing equality.

Status: the old proposed determinant equality is false at the base except
in special cases; any equivalence to it is only an equivalence to a false
target. The corrected same-chart determinant and original sheet-centred
selected-image Jacobian are **proved without a radius restriction**. The
countable physical `G_q` charge and general all-rank assembly remain open. Do not claim generic physical
`G_q` closure. The earlier interface file proves its exact inverse-to-cell,
scalar positivity, conditional equivalence, and concrete base counterexample
`periodic_canonical_base_det_ne_projected_scalar_at_half`.
Focused `lake env lean` exits 0; the printed axioms are only `propext`,
`Classical.choice`, and `Quot.sound`. The actual selected inverse COV,
determinant floor, frozen projection bound, and independent physical root-box
results remain valid; only direct substitution of `sqrt(G₀)/D` for the
canonical inverse Jacobian is ruled out.

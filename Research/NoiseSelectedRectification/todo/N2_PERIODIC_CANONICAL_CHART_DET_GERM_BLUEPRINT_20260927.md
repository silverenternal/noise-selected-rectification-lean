# Periodic canonical chart determinant germ

Owner: `N2PeriodicCanonicalChartDetGerm20260927.lean`.

The actual canonical ambientization is the inverse of the base product derivative. Its square-chart derivative at the base is the identity. For a sheet base `x = pairToPlane (s₀, 0)`, the frozen range projection is onto `v₀ = (sin(πs₀), -1)`, with `G₀ = ‖v₀‖² = 1 + sin(πs₀)²`. The live vertical derivative is `(sin(πs), 2h-1)`, so its frozen normal coefficient is `D/G₀`, where `D = 1 + sin(πs₀) sin(πs) - 2h`. The frozen tangent coordinate remains the identity. Thus the true canonical square-chart determinant should be `D/G₀`, and its inverse Jacobian `G₀/D` where `D > 0`.

Proof route: use `det_canonicalLocalCOVDerivative_eq_fixedPivot` on an arbitrary live sheet pivot cell. The cell has a singleton normal index. Reduce its matrix determinant to the sole Cramer entry, then use the actual periodic `fderiv` and the vertical normal-space theorem. This route avoids choosing a preferred residual coordinate and keeps the base derivative normalization. The formula is pointwise for a fixed sheet base; the germ follows by restricting to the explicit positive `D` window. No all-cell or `k ≥ 15` statement is implicit.

Completed: `periodicCanonicalChart_det_at_sheet_germ` proves the signed determinant `D/G₀` for every evaluation point `z` at a fixed sheet base. The proof reduces the actual chart through the arbitrary live Borel pivot to a singleton Cramer pairing, then uses the literal periodic `fderiv` and the vertical normal-space identity. `periodicOriginalSelectedForwardDet_eq_D_div_G` transfers this to the selected original chart when its allocation centre equals `(s₀,0)` and `D ≥ 0`. `periodicOriginalSelectedJacobian_eq_G_div_D` applies the existing safe-window positivity certificate on the selected image. The latter theorem uses only the radius bounds `r ≤ 1/8` and `r ≤ 1/(4π)`; there is no all-cell or `k ≥ 15` premise.

Validation: focused `lake env lean Research/NoiseSelectedRectification/N2PeriodicCanonicalChartDetGerm20260927.lean` exits 0. The printed axioms on all exported determinant and selected inverse theorems are only `propext`, `Classical.choice`, and `Quot.sound`.

## Original allocation, all-cell sign

The least reciprocal-grid index is a `Nat.find` of the full COV certificate. Its definition supplies no lower-index requirement such as `k ≥ 15`, so the safe-window radius inequalities should not be inserted as unconditional facts. They are unnecessary for the determinant sign. The *actual* `IsCanonicalOwnedCOVCell` certificate includes the strict oscillation bound `|det(z) - det(base)| < 1` throughout its source ball. The actual canonical ambientization has `det(base)=1`, hence `det(z)>0` on the whole original least-grid source. This gives `D>0` at every point of a sheet-centred selected allocated cell using `det=D/G₀` and `G₀>0`.

The new Lean results are `canonical_grid_signed_det_pos`, `periodicOriginalSelected_frozenD_pos_of_sheet_centre`, `periodic_originalSelectedSheetCell_frozenD_pos`, and `periodicOriginalSelectedJacobian_eq_G_div_D_of_sheet_centre`. The last theorem removes both small-radius hypotheses from the original selected inverse-Jacobian formula. Its only local premises are that the selected allocation centre is `(s₀,0)` and the parameter lies in the selected chart image. This is an all-cell statement for each such original allocation index, without claiming that every allocation index is sheet-centred. The certificate's strict oscillation makes a convexity/line-segment continuation argument unnecessary.
The module is registered in `lakefile.lean`; a fresh post-registration
`lake build` passed 10,454 jobs and the trusted-boundary check passed.

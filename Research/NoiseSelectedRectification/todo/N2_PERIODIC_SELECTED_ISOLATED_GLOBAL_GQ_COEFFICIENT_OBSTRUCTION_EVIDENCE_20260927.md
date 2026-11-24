# Original isolated-owner global `G_q` coefficient audit

`N2PeriodicSelectedIsolatedGlobalGqCoefficientObstruction20260927.lean` keeps the literal original selected allocation and its explicit canonical `hnonescape` premise. The theorem `exists_uniform_original_isolated_selected_determinant_floor` uses the existing theorem that nonescape bounds all actual isolated-root least-grid indices. It supplies one positive floor for every isolated-labelled selected index, including empty duplicate owners.

The same file evaluates the live intrinsic root integrand at `q = 0` exactly:

`exp (‖root k‖² / 2) * closedGridDerivedIntrinsicGqIntegrand 0 periodicNSRSSkeleton ... (root k) = 4 / π`.

Consequently, the ENNReal sum of this base-factor-weighted live `G_0` value over all integer roots is infinite. The exponential factor is already present in the full-cell likelihood-to-`G_q` coefficient of `N2PeriodicSelectedIsolatedFullCellGq20260927`; even before the reverse Gaussian constant is included, its naive rootwise majorant has lost all Gaussian decay. This proves an obstruction to directly summing **that coefficient certificate**. It does not assert divergence of the true likelihood sum, nor does it rule out a sharper source-weighted or noise-sensitive comparison. The true isolated-label likelihood has a separate finite quadratic budget in `N2PeriodicOriginalSelectedIsolatedLabelCharge20260927`.

Focused `lake env lean` compilation passed. The printed axioms for all three new theorems are exactly `propext`, `Classical.choice`, and `Quot.sound`.

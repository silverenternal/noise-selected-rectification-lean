# Original selected allocation: mixed projected-Gq and isolated likelihood

`N2PeriodicOriginalSelectedMixedChargeBridge20260927.lean` uses the **same original disjointified canonical allocation** under the explicit `hnonescape` premise. It combines the all-sheet-labelled projected `G_q` source charge with the isolated-labelled source-likelihood estimate. For every positive noise scale, the countable sheet charge plus the isolated likelihood (embedded into `ENNReal`) is at most

\[
4(1+108^q+54^q+162^q)e^{1/2} Z_\varepsilon
  + C_{\mathrm{iso}}\varepsilon^2,
\]

where `Z_ε` is the actual Gaussian-prior residual evidence, represented in Lean as `standardGaussianNormalizingConstant 2 * periodicEvidence ε`, and `C_iso` is the explicit `selectedIsolatedLikelihoodConstant`. No extra epsilon factor is claimed for the sheet `G_q` charge. The file also restates the exact physical-likelihood sheet/isolated partition on the original selected region alongside the isolated `O(ε²)` bound.

This is a **mixed charge**, not a proof that isolated-labelled cells have an intrinsic `G_q` chart-image budget. Sheet-labelled source cells may contain points outside the literal sheet tube; those points are included in the all-sheet projected charge. The physical off-sheet likelihood remains accounted for by the existing selected-region split, but neither that likelihood nor the isolated likelihood is identified with an intrinsic owner `G_q` integral.

`originalSelected_allLabelGq_of_isolatedComparison` names the remaining exact interface. A future actual-chart isolated charge `J` on the literal isolated-labelled selected indices must satisfy a uniform comparison

\[
\sum_i J_i(\varepsilon)\le C\int_{\text{isolated-labelled region}}
   e^{-|F|^2/(2\varepsilon^2)}\,d\gamma.
\]

The theorem then gives a complete all-label **likelihood-weighted** projected/isolated `G_q` bound by the sheet evidence term plus `C C_iso ε²`. At present there is no producer of `J` or this comparison; it would be incorrect to infer it from the rank-two source-likelihood bound alone. It also would not close the generic intrinsic Hausdorff owner budget or the unrestricted N2 physical majorant.

Focused validation: `lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalSelectedMixedChargeBridge20260927.lean` passed. `#print axioms` for all three theorems reports only `propext`, `Classical.choice`, and `Quot.sound` (no `sorry`).

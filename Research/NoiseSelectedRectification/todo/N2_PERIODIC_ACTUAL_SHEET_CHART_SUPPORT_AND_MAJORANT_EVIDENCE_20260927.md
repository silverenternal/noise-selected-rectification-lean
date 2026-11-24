# N2 actual original sheet chart support and common integrable majorant (2026-09-27)

`N2PeriodicActualSheetChartModelIdentification20260927.lean` closes the chart-identification gap left in the earlier scalar-model audit. Its theorem `periodic_actual_canonical_sheet_chart_eq_model` proves the **actual canonical `localCOVCellChart`** at the periodic sheet base `(s₀,0)` equals

```text
pairToPlane(s-s₀,
  h*(1+sin(πs₀)*sin(πs)-h)/(1+sin²(πs₀))).
```

The proof works through the genuine derivative-derived product equivalence. It separately identifies the projected residual component using the frozen derivative range and the tangential component using the horizontal derivative kernel. This is not a replacement projected chart. The same file proves `periodic_originalSelectedSheet_chartImage_subset_ball_four`: **every original sheet-centred selected chart image lies in the common `Metric.ball 0 4`**, using only containment in that very cell's reciprocal-grid source ball and the automatic radius `≤1`. No safe-window radius or uniform lower source radius is assumed for the support theorem.

`N2PeriodicOriginalSheetActualIntegrableMajorant20260927.lean` then makes the image-space majorant unconditional on support: `periodicSheetCommonImageMajorant q 4`, a constant `4*(1+108^q+54^q+162^q)` on `closedBall 0 4` and zero outside, is integrable on the common Plane. `actualOriginalSelectedSheet_jacobian_gaussian_le_integrableMajorant` bounds the true selected inverse Jacobian times physical Gaussian weight by this **same** function at each image point, under the source cell's actual safe-window inequalities `radius≤1/8` and `radius≤1/(4π)`. Those inequalities are not proved for every original least-grid sheet source here.

This closes the common integrable `g(w)` sub-obligation for safe sheet-centred cells. It does **not by this image-majorant method** prove an all-cell bound: countably many recentered chart images can overlap, so the integral of occupancy times `g` still needs a finite quantitative budget. A separate theorem, `N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.periodicOriginalSelectedProjectedGqCharge_allSheetLabels_le_evidence`, now gives a likelihood-weighted projected-`G_q` bound for every actual sheet label by charging disjoint **source** cells; that theorem controls a different quantity and requires no image occupancy estimate. Earlier-owner zero-slice projection is physical incidence, not image-coordinate injectivity. Isolated-centred cells are handled separately by their established `O(ε²)` source charge.

Focused checks passed for both files using `lake env lean`. The printed axiom sets of the chart identity, actual uniform support, integrability and majorant domination are only `propext`, `Classical.choice`, `Quot.sound`; neither file has `sorry` or an added axiom. Global `lakefile.lean` registration and full build remain with the root integrator.

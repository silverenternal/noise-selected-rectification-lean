# N2 original selected sheet common density bound (2026-09-27)

`N2PeriodicOriginalSheetCommonDensityBound20260927.lean` combines the true selected inverse Jacobian comparison with the already proved **literal periodic sheet** intrinsic `G_q` Gaussian envelope. For every original sheet-centred selected cell satisfying the safe-window inequalities on that cell's actual least-grid radius, it proves

```text
Jacobian_n(w) * gaussianWeight(inverse_n(w))
  ≤ 4 * (1 + 108^q + 54^q + 162^q).
```

This bound is independent of the selected index, centre and image point. The source theorem `originalSelectedSheet_jacobian_gaussian_le_four_Gq_of_radius` has an implicit `ContDiff ℝ 2` argument originating from its use of `periodicNSRSSkeleton_contDiff`; the new theorem supplies the actual proved periodic `ContDiff` certificate explicitly.

The module also defines a single compactly supported function `periodicSheetCommonImageMajorant q R` on the common physical chart-image plane and proves it integrable. Its theorem is conditional on a common image ball. **That condition has subsequently been discharged with `R=4` for every original sheet-centred selected chart image** by `N2PeriodicActualSheetChartModelIdentification20260927.lean`; `N2PeriodicOriginalSheetActualIntegrableMajorant20260927.lean` gives the resulting unconditional-support majorant theorem. The common numerical bound alone is a constant on the full plane and therefore is not integrable there. A common integrable majorant still cannot sum overlapping chart-image integrals without an occupancy or pushforward multiplicity bound. Earlier-owner zero-slice projection identifies physical sheet owners but does not make different chart coordinates a single physical coordinate.

The completed support certificate in this periodic model uses the fact that at a sheet base `(s₀,0)`, the frozen derivative sends the vertical unit vector to `(a,-1)` with `a=sin(πs₀)` and fixes the horizontal tangent. Applying its inverse to the projected residual and tangent coordinate gives the **Lean-proved exact actual chart identity**

```text
w = (s-s₀, h*(1+a*sin(πs)-h)/(1+a²))
```

for the physical point `(s,h)`, after the `pairToPlane` coordinate identification. On the original source ball, `|s-s₀|<r≤1` and `|h|<r≤1`; then `|w₂|<3`, so `‖w‖<4`. The actual chart equality and image inclusion are Lean theorems, recorded in `N2_PERIODIC_ACTUAL_SHEET_CHART_SUPPORT_AND_MAJORANT_EVIDENCE_20260927.md`. The remaining obstacle is weighted chart-image occupancy: every chart subtracts its own centre, so disjoint physical owner slices can map onto overlapping coordinates near `w=0`. The earlier-owner theorem does not by itself bound that overlap integral.

Focused verification: `lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalSheetCommonDensityBound20260927.lean` passed. Printed axiom sets are only `propext`, `Classical.choice`, `Quot.sound`; no `sorry` or added axiom is used. Global registration and replay belong to the root integrator.

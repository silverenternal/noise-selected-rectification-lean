# N2 sheet-centred chart model support (2026-09-27)

`N2PeriodicSheetCenteredChartModelSupport20260927.lean` formalizes the explicit model

```text
M(s₀,s,h) = pairToPlane(s-s₀,
  h*(1+sin(πs₀)*sin(πs)-h)/(1+sin²(πs₀))).
```

The theorem `periodicSheetCenteredChartModel_norm_lt_four` proves that `|s-s₀|<1` and `|h|<1` imply `‖M(s₀,s,h)‖<4`, uniformly in the unbounded sheet centre `s₀`. The proof uses only sine bounds and the literal Euclidean norm identity, and focused `lake env lean Research/NoiseSelectedRectification/N2PeriodicSheetCenteredChartModelSupport20260927.lean` passes with only standard axioms.

**This file's scope:** it proves the scalar model bound, not by itself the actual chart identity. The subsequent `N2PeriodicActualSheetChartModelIdentification20260927.lean` has now proved that exact identity and the actual original selected chart-image inclusion in `ball 0 4`; see `N2_PERIODIC_ACTUAL_SHEET_CHART_SUPPORT_AND_MAJORANT_EVIDENCE_20260927.md`.

The model bound is a proof atom used by the now-completed actual chart support theorem; it is not a substitute for the all-cell image occupancy budget.

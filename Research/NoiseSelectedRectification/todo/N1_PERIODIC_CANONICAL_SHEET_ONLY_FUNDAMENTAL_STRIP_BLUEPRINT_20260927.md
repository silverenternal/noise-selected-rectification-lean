# Original periodic canonical sheet sources: fundamental strip

`N1PeriodicCanonicalSheetOnlyLowerBand20260927.lean` proves a positive F-side coverage result for the **actual least reciprocal-grid source union**, with no `HasCanonicalNearLevelNonescape` premise:

```text
∃ r>0, ∀ s∈[0,2], ∀ y, |y|<r →
  pairToPlane(s,y) ∈ ⋃ sheet centres x, reciprocalGridCanonicalOwnedCOVCellSource(x).
```

The compact fundamental rectangle has a residual gap outside the original canonical region by `N2PeriodicCanonicalNonescapeProducer20260927.periodic_compact_core_canonical_gap`. The genuine residual obeys `‖F(s,y)‖ ≤ 2|y|` near the sheet by `N1PeriodicCanonicalSheetStripNecessity20260927`. This puts one fixed sheet strip into the original canonical union over `s∈[0,2]`.

To identify the covering branch, this file uses the previously derived actual isolated-root least-grid radius bound `≤1/2` from `N2PeriodicCanonicalBallProjection20260927`. Any point below height `1/2` has vertical distance greater than `1/2` from every isolated root, so no isolated source contains it. The canonical region therefore equals its original sheet-centered subunion on that entire lower band. Consequently the compact fundamental strip is covered by actual sheet sources, not by isolated sources or an explicit P1 proxy region.

The companion necessary theorem states that global canonical nonescape would force a global uniform sheet-source-only strip. The new unconditional theorem verifies this on one compact fundamental interval. Its global extension still requires translating the **selected source union** itself or proving uniform complete grid certificates directly across all translated sheet centres. Formula periodicity of F, its derivative, and the explicit P1 region do not supply that selected-source statement. Isolated-root near-level coverage remains a separate branch after sheet coverage is globalized.

Focused validation: `lake env lean Research/NoiseSelectedRectification/N1PeriodicCanonicalSheetOnlyLowerBand20260927.lean` exits 0. All printed theorem dependencies are `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`.

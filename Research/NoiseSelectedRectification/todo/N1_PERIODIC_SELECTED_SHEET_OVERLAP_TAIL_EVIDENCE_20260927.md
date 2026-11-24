# Same-allocation periodic selected-sheet overlap tail: checked evidence

Focused command:

```sh
lake env lean Research/NoiseSelectedRectification/N1PeriodicSelectedSheetOverlapTail20260927.lean
```

Passed on 2026-09-27. All four printed declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

`periodicSelectedSheetCell` is exactly `pairToPlane`'s preimage of the
original `nearLevelCanonicalAllocatedCell n`, intersected with the literal
periodic sheet tube. The module proves these cells measurable and pairwise
disjoint and identifies their initial-index tail with
`periodicSelectedPhysicalTail N ∩ periodicSheetTube` as an exact set
equality. No alternate atlas or allocation is substituted.

The local finite-noise bound is derived from the actual nonlinear periodic
residual by `N1PeriodicSelectedSheetPhysicalCharge20260927`. A single
Gaussian-weighted tangent overlap budget, consumed through
`N1BoundedTangentProjectionMultiplicity20260927`, makes its per-cell
coefficients summable and yields an **all-positive-ε** normalized tail bound
on the original canonical selected sheet. The theorem keeps both tangent
base containment and weighted overlap finiteness as hypotheses; neither is
proved for the opaque canonical selected source balls. It excludes the
isolated/cemetery region. No generic coarea or full-cell charge claim is
promoted.

# N1 periodic selected-sheet charge and overlap budget: checked evidence

Focused checks on 2026-09-27:

```sh
lake env lean Research/NoiseSelectedRectification/N1PeriodicSelectedSheetPhysicalCharge20260927.lean
lake env lean Research/NoiseSelectedRectification/N1BoundedTangentProjectionMultiplicity20260927.lean
```

Both pass. The three printed periodic-charge theorems and six printed
overlap-budget theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

The periodic module proves a pointwise separable Gaussian envelope from the
**true nonlinear residual energy**, an integral rank-one charge on every
measurable physical sheet subcell above a measurable tangent base, and the
literal original canonical selected-cell sheet-restriction caller. The
selected caller assumes `hnonescape` and whole-off-fibre tangent-base
containment; the latter is not inferred from the zero-normal section.

The overlap module proves exact countable charge domination by a uniform
finite multiplicity or a variable Gaussian-weighted integrable overlap
envelope. It converts the finite ENNReal charge sum to a summable real
coefficient and has two genuine NSR-S selected-allocation tail consumers.
Those consumers retain the local **whole-cell** off-fibre charge inequality
as a premise. The periodic theorem currently supplies that inequality only
on `selected cell ∩ sheet`; its tangent-base multiplicity and the
isolated/cemetery contribution have not been derived from canonical F-side
geometry. `N1_GENERIC_PHYSICAL_COAREA` remains blocked.

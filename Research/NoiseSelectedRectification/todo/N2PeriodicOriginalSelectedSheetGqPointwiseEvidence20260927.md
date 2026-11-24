# N2 original selected sheet: pointwise intrinsic Gq charge

The checked file is `N2PeriodicOriginalSelectedSheetGqPointwise20260927.lean`.
From the original canonical selected inverse, its proven exact Jacobian
`G₀/D`, the physical Gaussian monotonicity along vertical displacement, and
the literal sheet normal Gram bound, it proves

`selected inverse Jacobian × Gaussian weight ≤ 4 × closedGridDerivedIntrinsicGqIntegrand q`

at the **same horizontal sheet projection** of every selected-image point in
a sheet-centred original cell satisfying the stated phase/height safe window.
The companion theorem discharges this window from the actual least-grid
source radius. Both theorems retain the original allocation and its explicit
`HasCanonicalNearLevelNonescape` premise. They work for every `q : ℕ`.

Verification: from the repository root,
`lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalSelectedSheetGqPointwise20260927.lean`
exits 0. `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound` for each theorem.

This is a pointwise comparison, **not** an all-cell Gq integral theorem. The
current proof does not establish that horizontal projection preserves the
specific selected zero slice or its owner label, nor a bounded-multiplicity
change of variables from the selected chart image to that slice. These are
the next same-cell producer obligations. The source-radius condition is not
asserted for every original least-grid index; the existing index ≥ 15 lemma
can discharge it only on that explicit subset.

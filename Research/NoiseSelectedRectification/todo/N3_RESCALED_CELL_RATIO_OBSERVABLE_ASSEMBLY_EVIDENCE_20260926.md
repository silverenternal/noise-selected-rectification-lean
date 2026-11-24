# N3 rescaled physical-cell ratio assembly (2026-09-26)

## Implemented declaration

`P2N3RescaledCellRatioObservableAssembly20260926.lean` proves
`VPSP.P2N3RescaledCellRatioObservableAssembly20260926.boundedLipschitzConverges_of_rescaled_physical_cell_ratios`.

The caller supplies, for every unit bounded-Lipschitz test and cell index, the
Tendsto limit of the literal physical normalized ratio

```text
(∫ x in cellSet test i, num test i e x ∂μ) /
  (∫ x in cellSet test i, den test i e x ∂μ)
```

and one common finite-head tail estimate using exactly those ratios on the
genuine law and the named target law.  The theorem then invokes the common-cell
BL assembly endpoint and returns convergence of the genuine ambient law.

## Scope boundary

`cellSet`, numerator/denominator integrability, allocation-image identity,
normal-coordinate transport, remainder estimates, and the common tail are all
caller obligations.  The theorem does not infer a physical image, a `G_q`
majorant, a coarea formula, or a disjointification certificate.  Thus this is
a stronger ratio-shaped N3 caller, while `N3_FIXED_CELL_PHYSICAL_CALLER`
remains blocked until those geometric hypotheses are supplied.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/P2N3RescaledCellRatioObservableAssembly20260926.lean
```

Passed; the declaration reports only `propext`, `Classical.choice`, and
`Quot.sound`.

# R4 three-region positive-ratio interface evidence

Lean module: `Research/NoiseSelectedRectification/P2ThreeRegionSelection.lean`.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/P2ThreeRegionSelection.lean
```

The checker accepted the module.  The printed declarations depend only on the
repository's permitted logical boundary (`propext`, `Classical.choice`, and
`Quot.sound`); there is no `sorryAx` or custom axiom.

Reusable declarations:

- `VPSP.P2ThreeRegionSelection.quadratic_over_quartic_le`
- `VPSP.P2ThreeRegionSelection.tendsto_quadratic_over_quartic_zero`
- `VPSP.P2ThreeRegionSelection.exterior_over_quartic_le`
- `VPSP.P2ThreeRegionSelection.tendsto_exterior_over_quartic_zero`
- `VPSP.P2ThreeRegionSelection.normalized_quartic_deficit_le`
- `VPSP.P2ThreeRegionSelection.tendsto_normalized_quartic_mass_one`

Scope: this establishes only the positive-real comparison mechanism.  It does
not identify actual Gaussian weighted cutoff integrals with its abstract
arguments and does not assert a global posterior theorem.

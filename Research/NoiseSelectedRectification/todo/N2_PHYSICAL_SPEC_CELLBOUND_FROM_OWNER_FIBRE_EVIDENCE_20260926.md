# N2 physical Spec cellBound from owner-fibre budget — evidence (2026-09-26)

## Verified artifact

`N2PhysicalSpecCellBoundFromOwnerFibre20260926.lean` proves two axiom-free middleware lemmas:

- `cell_integral_le_owner_of_fibre_budget`: a repeated-label fibrewise `ENNReal.tsum` owner budget bounds every individual cell integral, with no injectivity or finite-fibre assumption.
- `cellBound_of_normalized_domination_and_fibre_budget`: finite-positive scale, a.e. normalized domination `g ε / c ε ≤ G n`, and the fibre budget imply the per-cell bound
  `∫⁻ x, g ε x ∂μ.restrict (E n) ≤ c ε * ownerMass (label n)`.

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N2PhysicalSpecCellBoundFromOwnerFibre20260926.lean
```

Result: success. The declaration axiom report contains only Lean infrastructure axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx` or user axiom.

## Boundary

This is an analytic composition middleware only. It does not produce the physical a.e. domination, chart/COV transport, Hausdorff zero-fibre identification, or the owner-fibre budget itself. Therefore the generic N2 normal-to-physical `Spec` interface remains blocked.

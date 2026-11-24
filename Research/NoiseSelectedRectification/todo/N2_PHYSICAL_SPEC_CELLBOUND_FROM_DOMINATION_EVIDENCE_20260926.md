# N2 physical Spec cellBound from normalized domination (2026-09-26)

## Lean artifact

`N2PhysicalSpecCellBoundFromDomination20260926.lean` proves the generic
ENNReal middleware
`lintegral_le_scale_mul_of_ae_div_le`: for a finite positive scale `c`, an
a.e. bound `g / c ≤ G` implies

```text
∫⁻ g ≤ c * ∫⁻ G.
```

The restricted form `cellBound_of_ae_normalized_domination` exposes the exact
per-cell interface needed by a physical `Spec` caller.

## Scope boundary

This theorem supplies only the analytic division/integration conversion.  It
does not produce the physical density, Hausdorff/COV transport, a.e. `G_q`
domination, or the owner-mass comparison.  Those remain N2 caller
obligations.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N2PhysicalSpecCellBoundFromDomination20260926.lean
```

Both declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

# N2 physical-density finite-head consumer evidence (2026-09-26)

`N2PhysicalDensityTailConsumer20260926.lean` proves
`exists_finset_uniform_physical_density_tail_lt`.

Given a finite source majorant budget on fixed cells, parameter-dependent
subcell containment, and an explicitly common `withDensity w` physical measure
whose density is AEMeasurable and bounded by finite `C` on each restricted
subcell, with source integrand `g` AEMeasurable and dominated by `M`, the
module extracts one finite index head with uniformly small physical restricted
integral tail. The proof applies the existing finite-head theorem to
`w*g ≤ C*M` and rewrites each physical integral by
`lintegral_withDensity_eq_lintegral_mul₀`.

This is an analytic caller theorem only. It does not construct the physical
density, chart/image identification, Hausdorff/coarea transport, or
noise-dependent normalized domination for NSR-S cells.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N2PhysicalDensityTailConsumer20260926.lean
```

The declaration's printed axioms are `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` or user axiom is used.

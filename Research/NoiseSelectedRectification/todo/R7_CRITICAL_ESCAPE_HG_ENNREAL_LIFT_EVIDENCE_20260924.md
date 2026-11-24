# R7 critical escape h/g ENNReal lift — evidence

Source: `R7CriticalEscapeHGEnnrealLift20260924.lean`.

The module proves the four finite-factor helpers
`criticalEscapeHGDensity_factor_pos`, `criticalEscapeHG_normalizer_factor_pos`,
`criticalEscapeHG_gaussian_factor_pos`, and
`criticalEscapeHG_softCutoff_pos`, followed by:

- `criticalEscapeHGDensity_eq_ofReal_realFactor`;
- `criticalEscapeHGDensity_eq_ofReal_h_dsoft`.

The latter is strictly the registered internal per-sign density identity on
`A>0`, `r>0`, and `K_L(1/2)>0`. It is not a manuscript-density or
measure-level result.

Direct source verification passed on 2026-09-24:

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalEscapeHGEnnrealLift20260924.lean
```

The module's `#print axioms` output contains only Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`; it contains no `sorry` or project axiom.
Registered-tree and full-boundary replay evidence must be recorded separately
after those replays complete.

# R2 lower sublevel-evidence atom: evidence

Module: `R2SublevelEvidenceLowerPower.lean`.

Verified declarations:

1. `sublevel_mass_mul_gaussian_scale_le_evidence` proves the exact fixed-scale inequality `V(a epsilon) exp(-a^2/2) <= Z(epsilon)`.
2. `evidence_lower_of_sublevel_lower_power` transfers a lower `epsilon^q` sublevel bound to a lower evidence bound with the exact factor `exp(-a^2/2)`.
3. `eventually_evidence_lower_of_eventually_sublevel_lower_power` gives the same transfer on `nhdsGT 0`.
4. `evidence_sandwich_of_sublevel_power_laws` packages that lower bound with the established shell upper estimate, retaining the exterior term `exp(-delta^2/(2 epsilon^2))`.

The module is independent of chart allocation, global tightness, and posterior normalization. Its proof audit is the focused Lean command

```text
lake env lean Research/NoiseSelectedRectification/R2SublevelEvidenceLowerPower.lean
```

This command passed on 2026-09-14. The printed axiom boundary for every listed
declaration is exactly `propext`, `Classical.choice`, and `Quot.sound`.
No `sorry`, custom axiom, novelty claim, or parent-gate update is introduced.

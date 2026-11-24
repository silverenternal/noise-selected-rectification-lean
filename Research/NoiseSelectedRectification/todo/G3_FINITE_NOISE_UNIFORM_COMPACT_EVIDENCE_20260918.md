# G3 finite-noise uniform-on-compact observable atom (2026-09-18)

`P3FiniteNoiseUniformCompact.lean` adds two kernel-checked conditional
theorems:

* `uniformContinuousOn_normalized_observable` upgrades the fixed-noise
  normalized expectation of a bounded measurable observable to
  `UniformContinuousOn` on every compact time set;
* `uniformContinuousOn_integral_energyProbabilityLaw` gives the same result
  for the packaged `ProbabilityMeasure` law.

The proof is exactly Heine--Cantor applied to the already proved fixed-noise
continuity theorem.  The noise scale is fixed, and the resulting modulus may
depend on that scale and on the compact set.  No small-noise uniform estimate,
selected zero-noise limit, weak source identification, or limiting PDE follows.

Focused replay from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P3FiniteNoiseUniformCompact.lean
```

The replay succeeds.  The two declarations report only the standard kernel
axioms `propext`, `Classical.choice`, and `Quot.sound`; the focused replay is
linter-clean (the unnecessary ambient topology section variables were removed).

This is a supporting G3 finite-noise atom; G3-1 and G3-2 remain blocked by the
global evolving-fibre/PDE and noise-limit obligations recorded in
`G3_GLOBAL_WEAK_PDE_BLOCKER_AUDIT_20260913.md`.

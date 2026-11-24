# G3-2 noise-uniform weak source limit evidence (2026-09-18)

`P3NoiseUniformWeakSourceLimit.lean` proves the conditional bridge
`tendsto_normalized_weak_source`.  For a countably generated noise filter it
assumes, explicitly:

1. eventual a.e.-strong measurability of source integrands `F n`;
2. one noise-independent integrable majorant `bound`;
3. a.e. pointwise convergence `F n x → f x`;
4. evidence convergence `Z n → z` with `z ≠ 0`.

It concludes convergence of normalized weak sources
`(∫ F n dμ) / Z n → (∫ f dμ) / z` by dominated convergence and continuity of
division.  The theorem has no `sorryAx` (only standard classical/propositional
axioms).

This does not close G3-2.  The current NSR-S interfaces do not provide the
single integrable bound independent of noise for the centered likelihood
derivative (the available energy estimate scales as `A/(2 ε²)`), nor the
pointwise a.e. source limit or a noise-uniform nonzero evidence limit.  Thus
the parent G3 gate remains `blocked`; this file records the exact hypotheses
that a future NSR-S/PDE argument must supply.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P3NoiseUniformWeakSourceLimit.lean
lake build FlowAArchitectureProofs
```

Both pass on 2026-09-18; the full build reports 9460 jobs.

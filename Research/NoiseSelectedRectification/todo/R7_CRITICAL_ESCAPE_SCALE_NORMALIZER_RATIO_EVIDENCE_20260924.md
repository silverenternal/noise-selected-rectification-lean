# R7 successor escape-scale / normalizer ratio — stages 03→05 evidence

The focused source proves:

- `tendsto_criticalManuscriptEscapeScale_succ_div_log_nat_succ_one`;
- `tendsto_criticalManuscriptEscapeScale_succ_div_scalarEquation49K_one`;
- `tendsto_selectedCriticalRoots_escapeScale_div_scalarEquation49K_one`.

Validation:

```text
lake env lean \
  Research/NoiseSelectedRectification/R7CriticalEscapeScaleNormalizerRatio20260924.lean
```

passed.  Printed axioms are only `propext`, `Classical.choice`, and
`Quot.sound`.

The root integrator registered the atom and included it in the final
trusted-boundary replay.  The
uniform-limit blocker therefore moves past `A_n/K_n→1` to the phase limits
inside `criticalEscapeDsoft`.

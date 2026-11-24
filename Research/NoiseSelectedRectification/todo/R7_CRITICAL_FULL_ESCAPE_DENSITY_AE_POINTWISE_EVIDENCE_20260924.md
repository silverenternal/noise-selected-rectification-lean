# R7 canonical full escape density AE limit — stages 03→05 evidence

The focused source proves:

- `ae_escape_coordinate_pos_ne_one`;
- `ae_tendsto_selectedCriticalRoots_fullEscapeReferenceDensity_toReal_uniform`.

Validation:

```text
lake env lean \
  Research/NoiseSelectedRectification/R7CriticalFullEscapeDensityAEPointwise20260924.lean
```

passed.  Both printed theorem dependencies are exactly `propext`,
`Classical.choice`, and `Quot.sound`.

The stage-05 output is the canonical successor-indexed AE convergence of the
literal full escape density to the fair-sign uniform density on the fixed
`escapePositiveReference`.  It supplies the pointwise input used by the
separately checked Scheffé and final event-supremum assembly.

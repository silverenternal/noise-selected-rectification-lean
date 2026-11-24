# R7 critical escape phase divergence — stages 03→05 evidence

The focused source proves:

- `tendsto_criticalEscapeG_mul_sub_atBot`;
- `tendsto_criticalEscapeG_mul_sub_atTop`;
- `tendsto_criticalEscapeDsoft_phase_one`;
- `tendsto_criticalEscapeDsoft_phase_zero`.

Validation:

```text
lake env lean \
  Research/NoiseSelectedRectification/R7CriticalEscapePhaseDivergence20260924.lean
```

passed, with only non-fatal style linter warnings.  Every printed theorem
depends exactly on `propext`, `Classical.choice`, and `Quot.sound`.

Stage 05 supplies the phase factor needed on `0<r<1` and `1<r`.  It does not
include the scale/normalizer ratio, the `criticalEscapeH` factor, endpoint
nullity, or any integration and total-variation conclusion.

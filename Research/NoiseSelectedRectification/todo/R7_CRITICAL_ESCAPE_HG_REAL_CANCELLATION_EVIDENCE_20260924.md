# R7 critical escape real-factor cancellation — evidence

Source: `R7CriticalEscapeHGRealCancellation20260924.lean`.

The module proves four trusted local declarations:

- `sqrt_exp_sub_one_eq_exp_half_mul_sqrt_one_sub_exp_neg`;
- `exp_div_sqrt_exp_sub_one_eq_exp_half_mul_h`;
- `normalizer_gaussian_cancel`;
- `criticalEscapeHGRealFactor_eq_h_dsoft`.

Direct module verification passed on 2026-09-24:

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalEscapeHGRealCancellation20260924.lean
```

Its `#print axioms` output contains only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`; no `sorry` or project axiom.
Registration and the full trusted-boundary replay are separate 05 evidence.

Registration/replay evidence on 2026-09-24:

```text
registered-tree build: 8,836 jobs passed
trusted boundary: 14,627 VPSP declarations passed
coverage: 545 cited / 1,183 import closure / 0 missing / 0 uncovered
```

`bash scripts/check_nsr_trusted_boundary.sh` and `git diff --check` also
passed.

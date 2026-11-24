# Distortion-factor continuity discovery (2026-09-13)

Searched Mathlib sources. Available names:

- `continuous_real_toNNReal : Continuous Real.toNNReal`;
- `ENNReal.continuous_rpow_const : Continuous (fun a => a ^ y)`;
- `ENNReal.continuous_ofReal : Continuous ENNReal.ofReal`.

There is no global ENNReal reciprocal continuity theorem because inversion is
not continuous at `∞`; `Continuous.inv₀` cannot synthesize `ContinuousInv₀
ℝ≥0∞`. The experiment `P2DistortionFactorLimit.lean` therefore remains
unclosed. A valid limit proof must work at the finite point 1 using an
explicit finite-neighborhood/`toReal` argument (or prove the factors via real
algebra before coercing), rather than applying global `fun_prop`.

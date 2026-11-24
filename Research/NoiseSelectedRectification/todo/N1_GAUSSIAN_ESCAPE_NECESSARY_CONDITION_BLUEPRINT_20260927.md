# N1 off-fibre Gaussian escape: blueprint and semantic boundary (2026-09-27)

## Question

Can a globally bounded forward derivative, a regular compact zero fibre, and a
finite intrinsic zero-section `G_q` coefficient alone bound full finite-noise
Gaussian evidence by `O(ε)`? No. The missing premise is a global near-level
nonescape or an equivalent off-fibre physical charge condition.

## Exact smooth model

On `ℝ` use standard Gaussian prior with density
`c exp(-x²/2)`, `c = (2π)^(-1/2)`, target zero, and
`F(x) = x exp(-x²)`. Then `F` is smooth, `F⁻¹(0)={0}`,
`F'(0)=1`, and `F'(x)=(1-2x²)exp(-x²)` is globally bounded.
Thus the zero-fibre normal Jacobian and its Gaussian-weighted `G₁` coefficient
are finite and positive. This model is **not** claimed to satisfy the complete
NSR-S clean-stratum/nonescape contract.

For each real `R≥2`, set `ε_R = R exp(-R²)`. The function
`x ↦ x exp(-x²)` is positive and decreasing on `[R,R+1]`; hence
`0≤F(x)≤ε_R` throughout that interval. The actual evidence therefore obeys

```
E(ε_R) = ∫ exp(-F(x)²/(2ε_R²)) c exp(-x²/2) dx
       ≥ c exp(-1/2) exp(-(R+1)²/2).
```

Consequently

```
E(ε_R)/ε_R ≥ c exp(-1/2)
  · exp(R²/2 - R - 1/2)/R → ∞.
```

The Lean atom in `N1GaussianEscapeNecessaryCondition20260927.lean` proves
`exp(x²/2-x-1/2)/x ≥ x/2-1` for every `x≥2`, and proves this ratio is
eventually above every real bound. It does **not** formalize the full Gaussian
integral or the model's differentiability. Those two displayed inequalities
are an analytic blueprint/counterexample argument, not a new Lean theorem.

## Gate decision

This excludes the proposed shortcut “finite zero-section `G_q` plus bounded
`DF` implies finite-noise physical charge” without a global near-level
condition. It leaves `N1_GENERIC_PHYSICAL_COAREA` **blocked**: a same-allocation
off-fibre coarea/charge comparison, or a summable F-side majorant together
with the necessary nonescape, remains to be derived. It is not a counterexample
to the full theorem under its stated nonescape and charge premises.

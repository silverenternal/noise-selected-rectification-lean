# Positive-Noise Vector Numerator

`RadialTwistPositiveNoiseNumerator.lean` defines the actual posterior vector
numerator

```text
N(c,t,z) = ∫ K(c,t,G(c,t,x),z)
              ((Tκ(x)-z)/(1-t)) dγ₂(x)
```

as a Bochner integral in `ℝ²`. For every fixed `c>0`, `t<1`, and `z`, the
integrand is continuous, strongly measurable, and integrable.

## Honest domination

Mathlib equips `ℝ×ℝ` with the product max norm, whereas radial twist preserves
the Euclidean quantity `radiusSquared`. The proof therefore does not claim
norm isometry. It combines the existing two-sided energy bridge with radial
preservation to obtain

```text
‖Tκ(x)‖ ≤ 2 ‖x‖.
```

Together with `K≤[2π(1-t)²c]⁻¹`, this yields the fixed-parameter majorant

```text
‖integrand(x)‖
  ≤ [2π(1-t)²c]⁻¹ |(1-t)⁻¹| (2‖x‖+‖z‖).
```

Its integrability follows from the already formalized standard-Gaussian `L²`
position moment, hence its first moment.

## Exact split and remaining boundary

Splitting the source Gaussian on the measurable radial core gives exactly

```text
N = Ncore + Noutside.
```

This is a Bochner-integral identity; neither outside contribution is erased.
The displayed majorant deteriorates as `t→1`. Accordingly this module does not
claim endpoint-uniform integrability, localized numerator cancellation,
differentiation under the integral, posterior-quotient regularity, or a
rectification generator.

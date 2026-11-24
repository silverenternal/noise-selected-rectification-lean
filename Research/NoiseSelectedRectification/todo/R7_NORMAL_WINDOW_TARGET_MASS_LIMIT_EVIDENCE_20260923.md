# R7 changing normal-window target mass limit — 2026-09-23

Status: **passed, kernel-checked scalar mass atom**.

`R7NormalWindowTargetMassLimit20260923.lean` keeps the source normal window
explicitly dependent on `n`:

```lean
r7TargetNormalWindowNatMeasure L beta n :=
  r7TargetJointMeasure L beta (Icc (-(n : ℝ)) n)
```

It proves three statements.

1. `tendsto_r7TargetNormalWindowNatMeasure_mass`: the total masses of these
   changing target-density measures converge to the total mass of
   `scalarPhysicalRawMeasure L beta`.
2. `tendsto_r7TargetNormalWindowNatMeasure_mass_to_integral_normalizer`: the
   same masses converge to the independently checked iterated physical
   normalizer.
3. `tendsto_r7NormalizedTargetNormalWindowNatMeasure_mass`: multiplying each
   changing target density by the verified global reciprocal normalizer makes
   its total mass converge to `1`.

The proof rewrites each target density measure through the existing exact
finite normal-skew COV, then applies the already verified increasing source
normal-window exhaustion.  The normalized result instead applies finite
measure continuity from below directly to the named posterior and rewrites
each term through normalized finite-window COV; it does not rely on an
unsupported ENNReal multiplication-continuity step.

This is only a scalar mass limit.  The target measures have distinct densities
because their normal windows change with `n`; the module does **not** claim
weak convergence, equality with an unrestricted target pushforward,
square/sign-coordinate convergence, total variation convergence, or a
posterior limit law.

Focused verification:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7NormalWindowTargetMassLimit20260923.lean
```

The command passed on 2026-09-23.  The three printed axiom reports contain
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

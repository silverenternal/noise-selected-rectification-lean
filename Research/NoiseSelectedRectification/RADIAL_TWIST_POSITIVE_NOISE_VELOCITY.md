# Concrete Positive-Noise Velocity

`RadialTwistPositiveNoiseVelocity.lean` joins the previously separate scalar
denominator and Bochner vector numerator. For every fixed `c>0`, `t<1`, and
observation `z`, it defines the actual conditional velocity

```text
v(c,t,z) = N(c,t,z) / D(c,t,z).
```

Lean proves that `D` is real, finite, and strictly positive. Under the radial
core assumptions, the core and outside denominators are separately positive,
and the full velocity is exactly their denominator-weighted mixture. Hence

```text
v_full - v_core = w_outside (v_outside - v_core).
```

The corresponding norm equality is also instantiated for the actual radial
denominators, so no triangle-inequality slack is introduced at this gate.

This identity makes the remaining endpoint obligation precise: either the
outside posterior weight must vanish, or the two branch velocities must agree.
Fixed-parameter existence alone proves neither alternative. No endpoint ODE,
rectification map, or viscosity generator is claimed in this module.

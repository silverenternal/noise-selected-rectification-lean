# Endpoint ODE: Minimal Noncircular Stability Bridge

Status: Lean-certified stability atom; radial instantiation open, 2026-08-04.

## The smallest useful statement

Write the endpoint integral equation in a Banach space as

```text
X_eta(1) = X_eta(0) + integral_0^1 a_eta(t) dt,
```

where `a_eta(t)=v_eta(t,X_eta(t))` is the **advected** velocity. If one can
prove, for a fixed integrable envelope `H`,

```text
||a_eta(t)-a_0(t)|| <= delta_eta H(t),
delta_eta -> 0,
```

then the endpoints converge. `EndpointODEStability.lean` proves the sharper
quantitative estimate

```text
|| integral a_eta - integral a_0 ||
  <= delta_eta integral H
```

and its filter-level endpoint consequence. This is not a reformulation of the
desired rectification limit: the difficult input is an independently proved
time-integrated estimate for the velocities evaluated along the reached
characteristics.

For the viscosity generator, the same theorem must be applied to the
normalized first-order remainder

```text
a_c(t)-a_0(t)-c w(t) = c delta_c H(t),  delta_c -> 0.
```

Thus ordinary endpoint convergence needs `o(1)` integrated error, while the
generator needs `o(c)`.

For the present radial witness the intended substitution is

```text
a_c(t,x) = posteriorVelocity(kappa,c,t, X_c(t,x)),
X_c(t,x) = x + integral_0^t a_c(s,x) ds.
```

The limiting integrand in the generator calculation is the first variation of
this *composed* expression, not merely the derivative of
`posteriorVelocity(kappa,c,t,z)` with `z` held fixed.

## Counterexample gate

Pointwise convergence is insufficient. The scalar spikes

```text
f_n(t) = n 1_(0,1/n)(t)
```

converge to zero for every fixed `t>0`, but their integrals remain one. This
rules out promotion from a fixed-`t` posterior limit to an endpoint map. An
Eulerian estimate at fixed `z` is also insufficient: a moving characteristic
may enter a moving spatial spike. The required estimate is for
`v_c(t,X_c(t))`, or follows from Eulerian estimates only after a separate
characteristic-stability/compression argument.

## Exact radial-twist obligations

The current radial files do not yet instantiate the theorem:

1. `RadialTwistLocalCorePosterior.lean` bounds the denominator at observations
   of the form `G_(c,t)(x0)` for an interior source chart. The ODE needs a
   chart transported along the actual characteristic `X_c(t)`.
2. The local denominator cancellation must be paired with an order-`1-t`
   numerator cancellation for the **complete** posterior quotient.
3. The outside continuum needs terminal uniform separation plus Gaussian
   tightness, or a direct proof that its branch velocity agrees with the core
   branch. The midpoint caustic cannot be suppressed by source-tail mass.
4. Eulerian quotient convergence must be converted to an advected estimate.
   A classical route needs an integrable spatial Lipschitz bound and Gronwall;
   an RLF route needs compression, representative independence, and stability.
5. One must prove the Bochner integral equation and uniqueness for the actual
   positive-noise rectification trajectory through `t=1`.
6. Generator identification additionally requires an envelope uniform in
   `c downarrow 0` for the normalized first-order remainder.

The first three items are posterior analysis; items four and five are the
LC4-to-LC5 endpoint bridge. None may be encoded as an axiom or folded into the
statement of the intended generator theorem.

## Promotion discipline

Following the recorded PFR/Tao-style workflow:

- the spike obstruction is a negative exploration result;
- `EndpointODEStability.lean` is a proved reusable atom;
- the six radial obligations above remain an analytic blueprint;
- only a successful instantiation may promote actual OU rectification LC4/LC5.

The stability atom is standard Bochner integration infrastructure and carries
no independent novelty claim. Potential originality, if any, remains in the
full posterior-to-rectification-to-polar-selection bridge.

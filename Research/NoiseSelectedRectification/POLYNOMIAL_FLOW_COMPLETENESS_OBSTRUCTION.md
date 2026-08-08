# Polynomial Flow Completeness Obstruction

Status: certified counterexample to the **pointwise classical-completeness**
formulation; it is not a counterexample to Gaussian-a.e. regular Lagrangian
flow.

## Closed counterexample

On `R^2`, set

```text
u_1(x,y) = x^2 (y^2-1),
u_2(x,y) = x y (2-x^2).
```

Direct expansion gives

```text
div u - (x,y) dot u = 0.
```

Thus `u` is infinitesimally divergence-free for standard Gaussian measure.
The horizontal axis is invariant and the ODE there is

```text
x' = -x^2,   y'=0.
```

Starting from `(-1,0)`, its unique classical solution is
`x(t)=-1/(1-t)`, which diverges at the finite positive time `t=1`.
`PolynomialFlowCompletenessObstruction.lean` proves the weighted-divergence
identity, the derivative of the explicit trajectory, and the premise-free
limit package

```text
t_n = 1-1/(n+1) -> 1,
x(t_n) = -(n+1) -> -infinity.
```

Therefore weighted divergence alone cannot justify the claim that every
polynomial coexact Gaussian field generates a globally complete classical
diffeomorphism flow.

## Why the a.e. route may survive

The exploding initial conditions above lie on a Gaussian-null axis. For any
finite time horizon, this polynomial field and its symmetric derivative lie in
all finite Gaussian `L^p` spaces, while `div_gamma u=0`. These are precisely
the kinds of hypotheses in Ambrosio--Figalli's existence and uniqueness
theorem for Gaussian `L^r`-regular flows; zero Gaussian divergence makes their
exponential negative-divergence condition automatic. Their theorem is an
external analytic input, not a Lean axiom and not yet an instantiated NSR
theorem.

The corrected programme must distinguish:

1. a **classical complete core**, with an independently proved growth or
   Lyapunov condition;
2. a **Gaussian-Sobolev tangent closure**, represented by regular Lagrangian
   flows modulo Gaussian-null sets.

Before the full Hermite-Hodge bridge is promoted, it must prove that the a.e.
flow gives a differentiable curve in the chosen `L^2(gamma)` topology and that
the rectification endpoint derivative is invariant under null-set
representatives. Merely citing regular-flow existence does not prove either
statement.

Primary sources: [Ambrosio--Figalli 2009](https://arxiv.org/abs/0803.1359),
[Ambrosio--Colombo--Figalli 2015](https://arxiv.org/abs/1406.3701).

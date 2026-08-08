# Gaussian Regular-Flow Tangent Bridge

Status: representative safety, global strong `L^p` Koopman continuity,
automatic Bochner measurability, and the Banach-valued Bochner--Cesaro tangent
step are Lean-certified. Regular-flow existence and its integral equation
remain a named external/formalization boundary.

## Proposition

Let `gamma_d` be standard Gaussian measure and let
`u : R^d -> R^d` be a polynomial field satisfying `div_gamma u=0`. Then the
Gaussian regular-flow theorem of Ambrosio--Figalli produces, for every finite
time horizon, a unique global `L^2`-regular flow `X_t` for Gaussian-a.e.
initial point. Its pushforward preserves `gamma_d`, and

```text
(X_t-Id)/t -> u  in L^2(gamma_d) as t downarrow 0.       (RLF-T)
```

The same construction for `-u`, together with the a.e. semigroup/uniqueness
property, gives the two-sided tangent germ modulo null sets.

## Verification of the external theorem's hypotheses

Use `p=q=2` in Ambrosio--Figalli Theorem 1.2. A finite-dimensional polynomial
and its derivative obey

```text
|u(x)| <= C(1+|x|^m),
|sym grad u(x)| <= C'(1+|x|^(m-1)).
```

All Gaussian moments are finite, so `u in L^2(gamma_d)` and
`sym grad u in L^2(gamma_d)`. By hypothesis, `div_gamma u=0`, hence it is in
`L^2` and

```text
exp(c [div_gamma u]_-)=1
```

for every `c>0`. The theorem therefore applies on every finite horizon and its
global-in-time clause applies. Its density estimate is at most one when the
negative divergence is zero. Since the pushforward has total mass one, the
density equals one Gaussian-a.e.; hence `(X_t)_# gamma_d=gamma_d`.

This verification uses polynomial growth, not pointwise completeness. The
premise-free Lean counterexample in
`PolynomialFlowCompletenessObstruction.lean` shows why that distinction is
necessary.

## Proof of the `L^2` tangent limit

The flow identity gives, for a.e. `x`,

```text
X_t(x)-x = integral_0^t u(X_s(x)) ds.
```

Minkowski's inequality yields

```text
||(X_t-Id)/t-u||_2
 <= (1/t) integral_0^t ||u compose X_s-u||_2 ds.         (1)
```

It remains to show strong continuity of composition at zero. Choose bounded
continuous `g` with `||u-g||_2<epsilon`. Measure preservation gives

```text
||(u-g) compose X_s||_2 = ||u-g||_2.
```

Because `X_s(x)->x` for a.e. `x`, dominated convergence gives
`||g compose X_s-g||_2 -> 0`. Thus

```text
limsup_(s->0) ||u compose X_s-u||_2 <= 2 epsilon.
```

Letting `epsilon->0` proves strong continuity. Its Cesaro average in (1)
proves (RLF-T).

## What this does and does not close

This bridge repairs the tangent **domain** for every polynomial Hermite-Hodge
direction without requiring every classical trajectory to exist. It does not
prove the rectification derivative, its endpoint-uniform nonlinear remainder,
or global polar selection. A full intended-object promotion still requires:

1. finite Gaussian moments for polynomial vector fields;
2. the exact finite-dimensional specialization of the regular-flow theorem,
   or a trusted formal equivalent proved from the continuity equation;
3. derivation of the flow integral equation from the selected
   Ambrosio--Figalli regular-flow object, rather than listing it as a free
   hypothesis;
4. invariance of every rectification construction under changes on
   Gaussian-null sets.

`RegularFlowTangentDomain.lean` now proves without project axioms:

- `L^p` composition is independent of the a.e. flow representative;
- pushforward laws and graph couplings `(Id,T)_#mu` are representative-safe;
- continuous measure-preserving classical maps act strongly continuously on
  finite `L^p` when the maps converge to identity;
- if merely measurable measure-preserving maps `X_n` converge a.e. to
  identity, every continuous `u in L^p` satisfies
  `u compose X_n -> u` strongly in `L^p`.
- a common conull set of continuous state trajectories and measure-preserving
  time slices induce a globally strongly continuous Koopman orbit on every
  finite `L^p`; bounded-continuous density and the common isometry constant
  extend the result to arbitrary `L^p` observables;
- `RegularFlowCesaroTangent.lean` proves the Banach-valued one-sided
  Bochner--Cesaro theorem and combines it with the regular-flow integral
  equation;
- strong Bochner measurability is derived from that global continuity, not
  supplied as an independent hypothesis;
- for arbitrary `u in L^2`, the combined theorem now needs only the primitive
  flow data, `flow 0 = Id` a.e., and the Bochner integral equation.

The composition theorem is derived from equidistribution of tail functions
and Vitali uniform integrability; norm convergence is not a hypothesis. The
combined tangent theorem still takes the integral equation as regular-flow
data, so it is a dependency theorem rather than the final Ambrosio--Figalli
instantiation.

Primary source: Ambrosio and Figalli, Theorem 1.2 and the regular-flow
semigroup results in [arXiv:0803.1359](https://arxiv.org/abs/0803.1359).

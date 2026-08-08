# Finite-Noise Hermite Boundary Layer

Status: the coordinate algebra, Jacobian, scalar change of variables, exact
truncated-Student integral, recovery of the first-Hermite skew multiplier, the
sharp fixed-refresh asymptotic (BL2), and the canonical coupled crossover (BL3)
compile in Lean. The general sequential form `k_j c_j -> lambda` is not yet
formalized. The identification with the actual rectification Frechet
derivative remains the central LRH analytic boundary.

## Exact reduction

For odd Hermite degree `n=2k+1`, the candidate multiplier is

```text
K_(r,k) = integral_0^1 (r/q_t) (a_t^2/q_t)^k dt,
a_t=t+(1-t)r,
q_t=a_t^2+(1-t)^2(1-r^2),       0<r<1.
```

Put `s=sqrt(1-r^2)` and

```text
u=s(1-t)/a_t.
```

Then

```text
1+u^2=q_t/a_t^2,     du/dt=-s/a_t^2,
u(1)=0,              u(0)=s/r.
```

Consequently the exact finite-refresh spectrum reduces to

```text
K_(r,k) = (r/s) integral_0^(s/r) (1+u^2)^(-(k+1)) du.       (BL1)
```

`HermiteFiniteNoiseBoundaryLayer.lean` proves every algebraic and derivative
identity and the interval-integral change of variables in (BL1).

For `k=0`, (BL1) gives

```text
K_(r,0)=(r/s) arctan(s/r)=(r/s) arccos(r),
```

recovering the independently proved first-Hermite skew multiplier.

## Sharp high-chaos asymptotic

For fixed `r in (0,1)`, set `v=sqrt(k)u` in (BL1):

```text
sqrt(k) K_(r,k)
  = (r/s) integral_0^(sqrt(k)s/r) (1+v^2/k)^(-(k+1)) dv.
```

The integrand converges pointwise to `exp(-v^2)`. On its support,
`v^2/k <= s^2/r^2`; the elementary inequality
`log(1+x) >= x/(1+x)` supplies an integrable Gaussian majorant independent of
`k`. Dominated convergence therefore yields

```text
lim_(k->infinity) sqrt(k) K_(r,k)
  = r sqrt(pi) / (2 sqrt(1-r^2)).                         (BL2)
```

Thus one finite refresh is compact on odd coexact chaos but has only
half-order spectral smoothing. It is not a Hodge heat step at high degree.

`HermiteBoundaryLayerAsymptotic.lean` proves (BL2) by extending the rescaled
kernel by zero, deriving the uniform Cauchy majorant `(1+v^2)^(-1)`, applying
dominated convergence on the whole line, and transporting the integral limit
back through the exact finite-refresh identity. Its main theorem assumes only
`0<r<1`; neither convergence nor the target constant is assumed.

Numerical quadrature was used only as an adversarial check. For
`r=0.25,0.5,0.8` and `k=1000`, the ratio of `sqrt(k)K_(r,k)` to the constant in
(BL2) was respectively `0.9998750`, `0.9998750`, and `0.9998750`.

## Coupled small-noise/high-frequency limit

Let `c=1-r^2`, take `c downarrow 0`, `k -> infinity`, and `kc -> lambda` in
`(0,infinity)`. Formula (BL1) predicts the nontrivial crossover

```text
K_(sqrt(1-c),k) -> F(lambda),
F(lambda) = lambda^(-1/2) integral_0^(sqrt(lambda)) exp(-v^2) dv.   (BL3)
```

Its two limits recover both regimes:

```text
F(lambda)=1-lambda/3+O(lambda^2)       as lambda downarrow 0,
F(lambda)~sqrt(pi)/(2 sqrt(lambda))    as lambda -> infinity.
```

This is the first candidate theorem here that genuinely links two scales:
the infinitesimal Gaussian Hodge heat generator and the algebraic boundary
layer of one finite rectification. It also exposes a noncommutation of the
small-noise and high-chaos limits.

`HermiteCrossoverKernel.lean` proves the canonical realization
`c_n=lambda/(n+1)` without assuming the target limit. It first proves moving-
boundary dominated convergence for any `r_n -> 1` with eventual
`0<r_n<=1`, then verifies those hypotheses for
`r_n=sqrt(1-lambda/(n+1))`, proves the exact scaling bridge back to the
finite-refresh multiplier, and concludes

```text
K_(sqrt(1-lambda/(n+1)),n+1) -> F(lambda).
```

The assumptions are geometric schedule conditions, not restatements of
integral or multiplier convergence.

The same file proves the exact unit-interval representation

```text
F(lambda)=integral_0^1 exp(-lambda*y^2)dy
```

and consequently proves `F(lambda) -> 1` as `lambda -> 0+`. It also proves
`sqrt(lambda)F(lambda) -> sqrt(pi)/2` as `lambda -> infinity`. Thus both edges
of the crossover are part of the trusted theorem, not only formal expansions.
The general sequential crossover remains to be promoted.

## FlowA consequence if LRH closes

The crossover parameter is `lambda approximately k*c`. Therefore a theorem-
derived controller should not choose one global refresh strength:

- estimate the unresolved coexact band degree `k` and energy;
- choose per-round variance on the scale `c approximately lambda_star/k`;
- use repeated weak refreshes when heat-like exponential accumulated-time
  damping is desired;
- do not expect one strong refresh to erase high-order errors exponentially;
- preserve low-frequency/property bands through existing channel-freeze
  adapters while damping high-frequency geometric/materialization bands.

This policy remains disabled. Promotion requires (i) the LRH Frechet-
derivative theorem with remainders and (ii) a uniform proof of (BL3) before any
real-metric comparison is interpreted as a theorem consequence.

# R2 noncompact Gaussian phase transition: complete model evidence

Status: **proved as a conventional analysis result for the literal scalar
model below; threshold algebra kernel-checked in
`R2NoncompactBetaPhaseAlgebra.lean` (not yet registered in the project-wide
trusted-boundary manifest).**  This is neither an NSR-S theorem nor a
novelty/priority claim.

## Model and normalization

Let `beta > 0`, let `(X,Y)` have independent standard normal laws, and use
the *unnormalized* Gaussian residual likelihood

```text
L_epsilon(x,y) = exp(-F_beta(x,y)^2/(2 epsilon^2)),
F_beta(x,y) = exp(-beta x^2) y.
```

The evidence is

```text
Z_beta(epsilon) = E[L_epsilon(X,Y)],       epsilon > 0.
```

This exact convention matters: a likelihood containing a prefactor depending
on `epsilon`, or a different variance for either prior coordinate, changes
the displayed constants.

Conditioning on `X=x` and completing the one-dimensional Gaussian square
gives the exact identity

```text
E_Y exp(-exp(-2 beta x^2) Y^2/(2 epsilon^2))
  = 1 / sqrt(1 + epsilon^(-2) exp(-2 beta x^2)),

Z_beta(epsilon)
  = integral_R phi(x) / sqrt(1 + epsilon^(-2) exp(-2 beta x^2)) dx,
phi(x) = (2 pi)^(-1/2) exp(-x^2/2).
```

The zero fibre is exactly `R x {0}` and `d_y F_beta(x,0)=exp(-beta x^2)` is
nonzero at every finite `x`, but has no positive global lower bound.

## Theorem

Put `L=log(1/epsilon)`.  As `epsilon -> 0+`,

```text
0 < beta < 1/2:
  Z_beta(epsilon) / epsilon -> (1-2 beta)^(-1/2).

beta = 1/2:
  Z_(1/2)(epsilon) / (epsilon sqrt(L)) -> 2/sqrt(pi).

beta > 1/2:
  Z_beta(epsilon) sqrt(L) / epsilon^(1/(2 beta))
    -> B((2 beta-1)/(4 beta), 1/(4 beta)) / (2 sqrt(2 pi beta)).
```

Here `B(a,b)=integral_0^infinity t^(a-1)(1+t)^(-a-b) dt`.  Both parameters
in the last display are positive exactly when `beta>1/2`; hence its constant
is finite and strictly positive.  The third scale is consequently
`epsilon^(1/(2 beta))/sqrt(log(1/epsilon))`, with its exact coefficient.

## Proof audit

### Subcritical regime

Rewrite the exact formula as

```text
Z_beta(epsilon)/epsilon
 = integral_R phi(x) exp(beta x^2)
       / sqrt(1 + epsilon^2 exp(2 beta x^2)) dx.
```

The integrand converges pointwise to `phi(x) exp(beta x^2)` and is dominated
by that function.  It is integrable precisely for `beta<1/2`, and completing
the Gaussian square gives its integral `(1-2 beta)^(-1/2)`.  Dominated
convergence proves the first line.

### Critical regime

After symmetry and `x=sqrt(L)s`, the exact quotient is

```text
Z_(1/2)(epsilon)/(epsilon sqrt(L))
 = sqrt(2/pi) integral_0^infinity
       [1 + exp(L(s^2-2))]^(-1/2) ds.
```

It converges to the indicator of `(0,sqrt(2))`.  For a direct rigorous
argument, first work on `[0,sqrt(2)+delta]`, where bounded convergence
applies.  On `[sqrt(2)+delta,infinity)`, bound the integrand by
`exp(-L(s^2-2)/2)`; its integral tends to zero.  Then let `delta` decrease
to zero.  The limit is `sqrt(2/pi)*sqrt(2)=2/sqrt(pi)`.

### Supercritical regime

Use `t=x^2` after symmetry, then translate the endpoint by
`t=L/beta+u`.  The exact expression becomes

```text
Z_beta(epsilon) sqrt(L) / epsilon^(1/(2 beta))
 = sqrt(beta/(2 pi)) integral_(-L/beta)^infinity
     exp(-u/2) / sqrt(1+exp(-2 beta u))
     / sqrt(1 + beta*u/L) du.                         (S)
```

For `beta>1/2`, the first two factors are integrable on the whole line:
their left and right tails are respectively bounded by constant multiples of
`exp((beta-1/2)u)` and `exp(-u/2)`.  To justify the moving square-root factor
in (S), split at any fixed `-A` and `A`.  On `[-A,A]` it tends uniformly to
one.  On the right tail it is bounded by one.  On the negative moving part,
write `c=beta-1/2>0` and split once more at `u=-L/(2 beta)`.  The portion
`[-L/(2 beta),-A]` has square-root factor at most `sqrt(2)`.  On the endpoint
portion put `v=L/beta+u`; its absolute contribution is bounded by a constant
times

```text
exp(-c L/beta) integral_0^(L/(2 beta)) exp(c v) v^(-1/2) dv
 <= C sqrt(L) exp(-c L/(2 beta)),
```

which tends to zero.  First send `L` to infinity, then `A` to infinity.
This is a standard three-piece dominated-convergence proof of convergence of
(S) to

```text
sqrt(beta/(2 pi)) I_beta,
I_beta = integral_R exp(-u/2)/sqrt(1+exp(-2 beta u)) du.
```

Finally set `q=exp(2 beta u)` to obtain

```text
I_beta = (1/(2 beta))
  B((2 beta-1)/(4 beta), 1/(4 beta)),
```

which proves the asserted constant.  This calculation also isolates why the
critical proof needs a logarithmic factor and why the supercritical leading
mass occurs near `|x|=sqrt(L/beta)`, rather than in a fixed tube.

## Kernel-checked atom

`R2NoncompactBetaPhaseAlgebra.lean` proves the exact phase inequalities:
`beta<1/2`, `beta=1/2`, and `beta>1/2` correspond to the signs of
`1-2 beta`; above the boundary `1/(2 beta)` lies in `(0,1)`.  It deliberately
does not present the analytic asymptotic as Lean-checked.

## Independent numerical check

Using 40-decimal `mpmath` quadrature of the exact one-dimensional formula,
the normalized values at `epsilon=10^-24` were:

| beta | normalization | observed | predicted |
| --- | --- | ---: | ---: |
| 1/4 | `Z/epsilon` | 1.41421356237 | 1.41421356237 |
| 1/2 | `Z/(epsilon sqrt(L))` | 1.13535979897 | 1.12837916710 |
| 1 | `Z sqrt(L)/epsilon^(1/2)` | 1.48091812803 | 1.47933755959 |
| 2 | `Z sqrt(L)/epsilon^(1/4)` | 1.38888501313 | 1.42115240153 |

The slower approach for `beta=2` is expected from the endpoint correction;
at `epsilon=10^-60` it is 1.40735133397.  These checks do not replace the
proof above.

## Scope and next gate

This settles the exact explicit model only.  It supplies a sharp warning
that pointwise regularity of a noncompact fibre does not determine a uniform
local `epsilon` law.  It does not prove a general nonproper coarea theorem,
ambient tightness, posterior selection, NSR-S, publication novelty, or a
literature priority claim.  A manuscript use still needs theorem-level
primary-source comparison and, for generalization, independently stated
tail hypotheses.
